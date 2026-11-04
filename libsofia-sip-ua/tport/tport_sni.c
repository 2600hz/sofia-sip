/*
 * This file is part of the Sofia-SIP package
 *
 * Copyright (C) 2026 Luis Azedo
 *
 * This library is free software; you can redistribute it and/or
 * modify it under the terms of the GNU Lesser General Public License
 * as published by the Free Software Foundation; either version 2.1 of
 * the License, or (at your option) any later version.
 *
 * This library is distributed in the hope that it will be useful, but
 * WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the GNU
 * Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public
 * License along with this library; if not, write to the Free Software
 * Foundation, Inc., 51 Franklin St, Fifth Floor, Boston, MA
 * 02110-1301 USA
 *
 */

/**@CFILE tport_sni.c
 * @brief Server certificates chosen by the TLS server name (SNI)
 *
 * A TLS or WSS listener presents its own certificate, unless the client
 * asks, with the server_name extension, for a name the transport master has
 * another certificate for. Certificates are given in memory with
 * tport_sni_add(); a name with none can be asked for with a callback
 * (tport_sni_bind()), and the handshake waits for the answer.
 *
 * Everything runs on the thread of the tport root.
 *
 * @author Luis Azedo
 */

#include "config.h"

#include <sofia-sip/su_types.h>
#include <sofia-sip/su.h>
#include <sofia-sip/su_alloc.h>
#include <sofia-sip/su_wait.h>
#include <sofia-sip/su_string.h>

#include "tport_internal.h"
#include "tport_tls.h"
#if HAVE_SOFIA_NTH
#include "tport_ws.h"
#endif

#include <openssl/ssl.h>
#include <openssl/err.h>
#include <openssl/pem.h>
#include <openssl/x509.h>
#include <openssl/x509v3.h>

#include <string.h>
#include <errno.h>
#include <limits.h>

#if HAVE_FUNC
#elif HAVE_FUNCTION
#define __func__ __FUNCTION__
#else
static char const __func__[] = "tport_sni";
#endif

/* OpenSSL 1.1.1 and later can suspend a handshake in the client hello */
#ifdef SSL_CLIENT_HELLO_SUCCESS
#define TPORT_SNI 1
#else
#define TPORT_SNI 0
#endif

/** How long a handshake waits for the application by default (ms) */
#define TPORT_SNI_TIMEOUT 2000
/** How long a name without a certificate is not asked for again (ms) */
#define TPORT_SNI_NONE_TTL 30000
/** Longest server name (RFC 1035) */
#define TPORT_SNI_NAME_MAX 253

typedef struct tport_sni_s tport_sni_t;
typedef struct tport_sni_cert_s tport_sni_cert_t;
typedef struct tport_sni_none_s tport_sni_none_t;
typedef struct tport_sni_wait_s tport_sni_wait_t;

/** A name served with a certificate other than the listener's */
struct tport_sni_cert_s {
  tport_sni_cert_t *c_next;
  char             *c_name;	/**< Lower case; "*.example.com" for a wildcard */
  SSL_CTX          *c_ctx;	/**< Own reference */
};

/** A name the application has no certificate for */
struct tport_sni_none_s {
  tport_sni_none_t *n_next;
  char             *n_name;
  su_time_t         n_until;
};

/** A handshake waiting for the certificate of a name */
struct tport_sni_wait_s {
  tport_sni_wait_t *w_next;
  tport_t          *w_tport;	/**< Removed by tport_sni_forget() */
  char             *w_name;
  su_time_t         w_deadline;
};

struct tport_sni_s {
  su_home_t         sni_home[1];
  tport_master_t   *sni_master;
  tport_sni_f      *sni_callback;
  void             *sni_magic;
  unsigned          sni_timeout;	/**< ms */
  su_timer_t       *sni_timer;
  tport_sni_cert_t *sni_certs;
  tport_sni_none_t *sni_nones;
  tport_sni_wait_t *sni_waits;
  tport_sni_wait_t *sni_resuming;	/**< Being resumed now */
};

#if TPORT_SNI

static void tport_sni_arm(tport_sni_t *sni, int now);

static tport_sni_t *tport_sni_get(tport_t *self)
{
  tport_master_t *mr;
  tport_sni_t *sni;

  if (!self || !(mr = self->tp_master)) {
    errno = EINVAL;
    return NULL;
  }

  if (mr->mr_sni)
    return mr->mr_sni;

  if (!(sni = su_home_new(sizeof *sni)))
    return NULL;

  sni->sni_master = mr;
  sni->sni_timeout = TPORT_SNI_TIMEOUT;
  sni->sni_timer = su_timer_create(su_root_task(mr->mr_root), 0);
  if (!sni->sni_timer) {
    su_home_unref(sni->sni_home);
    return NULL;
  }

  return mr->mr_sni = sni;
}

/** Copy a server name, lower case, without a final dot.
 *
 * @return the length, or 0 if the name is empty, too long or not a host name
 */
static size_t tport_sni_name(char *dst, size_t dstlen,
			     char const *src, size_t len)
{
  size_t i;

  if (len > 0 && src[len - 1] == '.')
    len--;

  if (len == 0 || len > TPORT_SNI_NAME_MAX || len >= dstlen)
    return 0;

  for (i = 0; i < len; i++) {
    unsigned char c = (unsigned char)src[i];

    if (c >= 'A' && c <= 'Z')
      c += 'a' - 'A';
    else if (!(c >= 'a' && c <= 'z') && !(c >= '0' && c <= '9') &&
	     c != '-' && c != '.' && c != '_' && !(c == '*' && i == 0))
      return 0;

    dst[i] = (char)c;
  }

  dst[len] = '\0';

  return len;
}

/** The host name the client asked for in its hello, if any */
static size_t tport_sni_hello_name(SSL *ssl, char name[], size_t namelen)
{
  unsigned char const *p;
  size_t remaining, len;

  if (!SSL_client_hello_get0_ext(ssl, TLSEXT_TYPE_server_name, &p, &remaining))
    return 0;

  /* ServerNameList: length (2), then NameType (1, host_name = 0),
     HostName length (2) and the name (RFC 6066 section 3) */
  if (remaining < 2 || (size_t)((p[0] << 8) | p[1]) != remaining - 2)
    return 0;
  p += 2, remaining -= 2;

  if (remaining < 3 || p[0] != TLSEXT_NAMETYPE_host_name)
    return 0;

  len = (size_t)((p[1] << 8) | p[2]);
  p += 3, remaining -= 3;

  if (len > remaining || memchr(p, '\0', len))
    return 0;

  return tport_sni_name(name, namelen, (char const *)p, len);
}

/** The context serving @a name: its own, or a wildcard one level up */
static SSL_CTX *tport_sni_find(tport_sni_t const *sni, char const *name)
{
  tport_sni_cert_t const *c;
  char const *parent = strchr(name, '.');

  for (c = sni->sni_certs; c; c = c->c_next)
    if (strcmp(c->c_name, name) == 0)
      return c->c_ctx;

  if (parent && parent[1])
    for (c = sni->sni_certs; c; c = c->c_next)
      if (c->c_name[0] == '*' && c->c_name[1] == '.' &&
	  strcmp(c->c_name + 2, parent + 1) == 0)
	return c->c_ctx;

  return NULL;
}

/** Is @a name known to have no certificate? */
static int tport_sni_is_none(tport_sni_t *sni, char const *name)
{
  su_time_t now = su_now();
  tport_sni_none_t *n, **nn;

  for (nn = &sni->sni_nones; (n = *nn);) {
    if (su_time_cmp(n->n_until, now) <= 0) {
      *nn = n->n_next;
      su_free(sni->sni_home, n->n_name);
      su_free(sni->sni_home, n);
      continue;
    }
    if (strcmp(n->n_name, name) == 0)
      return 1;
    nn = &n->n_next;
  }

  return 0;
}

static void tport_sni_none_drop(tport_sni_t *sni, char const *name)
{
  tport_sni_none_t *n, **nn;

  for (nn = &sni->sni_nones; (n = *nn);) {
    if (strcmp(n->n_name, name) == 0) {
      *nn = n->n_next;
      su_free(sni->sni_home, n->n_name);
      su_free(sni->sni_home, n);
    }
    else
      nn = &n->n_next;
  }
}

static int tport_sni_none_add(tport_sni_t *sni, char const *name)
{
  tport_sni_none_t *n;

  tport_sni_none_drop(sni, name);

  if (!(n = su_zalloc(sni->sni_home, sizeof *n)) ||
      !(n->n_name = su_strdup(sni->sni_home, name))) {
    su_free(sni->sni_home, n);
    return -1;
  }

  n->n_until = su_time_add(su_now(), TPORT_SNI_NONE_TTL);
  n->n_next = sni->sni_nones, sni->sni_nones = n;

  return 0;
}

/** Serve @a name with @a ctx, in place of what served it before */
static int tport_sni_cert_set(tport_sni_t *sni, char const *name, SSL_CTX *ctx)
{
  tport_sni_cert_t *c;

  for (c = sni->sni_certs; c; c = c->c_next)
    if (strcmp(c->c_name, name) == 0)
      break;

  if (!c) {
    if (!(c = su_zalloc(sni->sni_home, sizeof *c)) ||
	!(c->c_name = su_strdup(sni->sni_home, name))) {
      su_free(sni->sni_home, c);
      return -1;
    }
    c->c_next = sni->sni_certs, sni->sni_certs = c;
  }

  SSL_CTX_up_ref(ctx);
  if (c->c_ctx)
    SSL_CTX_free(c->c_ctx);
  c->c_ctx = ctx;

  tport_sni_none_drop(sni, name);

  return 0;
}

/** Continue a handshake that waited for a certificate */
static void tport_sni_resume(tport_t *tp)
{
  if (tp->tp_closed)
    return;

#if HAVE_SOFIA_NTH
  if (su_casematch(tp->tp_protoname, "wss")) {
    tport_ws_sni_resume(tp);
    return;
  }
#endif

  tls_handshake(tp);
}

/** Resume the handshakes whose name has an answer, or no more time */
static void tport_sni_wakeup(su_root_magic_t *magic, su_timer_t *t,
			     su_timer_arg_t *arg)
{
  tport_sni_t *sni = (tport_sni_t *)arg;
  su_time_t now = su_now();
  tport_sni_wait_t *w, **ww, **tail = &sni->sni_resuming;

  (void)magic, (void)t;

  for (ww = &sni->sni_waits; (w = *ww);) {
    int ready = tport_sni_find(sni, w->w_name) ||
      tport_sni_is_none(sni, w->w_name);

    if (!ready && su_time_cmp(w->w_deadline, now) > 0) {
      ww = &w->w_next;
      continue;
    }

    if (!ready) {
      /* No answer in time: the listener's certificate, for a while */
      SU_DEBUG_3(("%s: no certificate for \"%s\" in time\n",
		  __func__, w->w_name));
      tport_sni_none_add(sni, w->w_name);
    }

    *ww = w->w_next, w->w_next = NULL;
    *tail = w, tail = &w->w_next;
  }

  /* One at a time: a resumed handshake may close another waiting tport,
     which then leaves this list too (tport_sni_forget()) */
  while ((w = sni->sni_resuming)) {
    tport_t *tp = w->w_tport;

    sni->sni_resuming = w->w_next;
    su_free(sni->sni_home, w->w_name);
    su_free(sni->sni_home, w);

    tport_sni_resume(tp);
  }

  tport_sni_arm(sni, 0);
}

/** Wake up for the next deadline, or at once */
static void tport_sni_arm(tport_sni_t *sni, int now)
{
  tport_sni_wait_t *w;
  su_time_t next, t0 = su_now();
  su_duration_t ms;

  if (!sni->sni_waits) {
    su_timer_reset(sni->sni_timer);
    return;
  }

  if (now) {
    su_timer_set_interval(sni->sni_timer, tport_sni_wakeup,
			  (su_timer_arg_t *)sni, 0);
    return;
  }

  next = sni->sni_waits->w_deadline;
  for (w = sni->sni_waits->w_next; w; w = w->w_next)
    if (su_time_cmp(w->w_deadline, next) < 0)
      next = w->w_deadline;

  ms = su_duration(next, t0);
  if (ms < 0)
    ms = 0;

  su_timer_set_interval(sni->sni_timer, tport_sni_wakeup,
			(su_timer_arg_t *)sni, ms);
}

/** OpenSSL calls this with the client hello of a server connection.
 *
 * @a arg is the transport master, set by tport_sni_install().
 */
static int tport_sni_client_hello(SSL *ssl, int *alert, void *arg)
{
  tport_master_t *mr = (tport_master_t *)arg;
  tport_sni_t *sni = mr ? mr->mr_sni : NULL;
  tport_sni_wait_t *w;
  tport_t *tp;
  SSL_CTX *ctx;
  char name[TPORT_SNI_NAME_MAX + 1];
  int asked = 0;

  (void)alert;

  if (!sni || !tport_sni_hello_name(ssl, name, sizeof name))
    return SSL_CLIENT_HELLO_SUCCESS;	/* The listener's certificate */

  if ((ctx = tport_sni_find(sni, name))) {
    if (SSL_get_SSL_CTX(ssl) != ctx)
      SSL_set_SSL_CTX(ssl, ctx);
    return SSL_CLIENT_HELLO_SUCCESS;
  }

  if (!sni->sni_callback || tport_sni_is_none(sni, name))
    return SSL_CLIENT_HELLO_SUCCESS;

  tp = (tport_t *)SSL_get_ex_data(ssl, tls_sni_ex_index());
  if (!tp)
    return SSL_CLIENT_HELLO_SUCCESS;

  for (w = sni->sni_waits; w; w = w->w_next) {
    if (w->w_tport == tp)
      return SSL_CLIENT_HELLO_RETRY;	/* Still waiting */
    if (strcmp(w->w_name, name) == 0)
      asked = 1;
  }

  if (!(w = su_zalloc(sni->sni_home, sizeof *w)) ||
      !(w->w_name = su_strdup(sni->sni_home, name))) {
    su_free(sni->sni_home, w);
    return SSL_CLIENT_HELLO_SUCCESS;
  }

  w->w_tport = tp;
  w->w_deadline = su_time_add(su_now(), sni->sni_timeout);
  w->w_next = sni->sni_waits, sni->sni_waits = w;

  tport_sni_arm(sni, 0);

  SU_DEBUG_5(("%s(%p): waiting for a certificate for \"%s\"\n",
	      __func__, (void *)tp, name));

  /* The answer may come at once: the handshake resumes from the timer */
  if (!asked)
    sni->sni_callback(sni->sni_magic, mr->mr_master, name);

  return SSL_CLIENT_HELLO_RETRY;
}

#endif /* TPORT_SNI */

/** Let a server context of @a mr choose its certificate by server name */
void tport_sni_install(SSL_CTX *ctx, tport_master_t *mr)
{
#if TPORT_SNI
  if (ctx && mr)
    SSL_CTX_set_client_hello_cb(ctx, tport_sni_client_hello, mr);
#endif
}

/** A tport goes away: it waits for nothing any more */
void tport_sni_forget(tport_master_t *mr, tport_t *tp)
{
  tport_sni_t *sni = mr ? mr->mr_sni : NULL;
  tport_sni_wait_t *w, **ww;
  int list;

  if (!sni)
    return;

  for (list = 0; list < 2; list++) {
    ww = list ? &sni->sni_resuming : &sni->sni_waits;
    while ((w = *ww)) {
      if (w->w_tport == tp) {
	*ww = w->w_next;
	su_free(sni->sni_home, w->w_name);
	su_free(sni->sni_home, w);
      }
      else
	ww = &w->w_next;
    }
  }
}

/** The transport master goes away */
void tport_sni_destroy(tport_master_t *mr)
{
  tport_sni_t *sni = mr ? mr->mr_sni : NULL;
  tport_sni_cert_t *c;

  if (!sni)
    return;

  mr->mr_sni = NULL;

  su_timer_destroy(sni->sni_timer), sni->sni_timer = NULL;

  for (c = sni->sni_certs; c; c = c->c_next)
    SSL_CTX_free(c->c_ctx), c->c_ctx = NULL;

  su_home_unref(sni->sni_home);
}

/** Ask the application for the certificates of server names.
 *
 * When a TLS or WSS client asks, with the server_name extension (SNI), for
 * a name with no certificate of its own, the transport master calls
 * @a callback with the name, on the thread of its root, and the handshake
 * waits for an answer: tport_sni_add() with the certificate, or
 * tport_sni_none() if there is none. The callback must not block; it may
 * answer at once, or later. A client asking for a name being asked for
 * already waits for the same answer.
 *
 * When there is no answer within @a timeout milliseconds, the handshake
 * goes on with the listener's own certificate, and so do the next ones
 * for that name for 30 seconds, as after tport_sni_none().
 *
 * Without a callback (@a callback NULL, the default), a name with no
 * certificate gets the listener's.
 *
 * @param self      transport master (or any of its transports)
 * @param callback  called with each name to look up
 * @param magic     argument of @a callback
 * @param timeout   milliseconds to wait for an answer (0 for 2000)
 *
 * @retval 0 when successful
 * @retval -1 upon an error (OpenSSL without client hello callbacks)
 *
 * @sa tport_sni_add(), tport_sni_none(), tport_sni_remove()
 */
int tport_sni_bind(tport_t *self, tport_sni_f *callback, void *magic,
		   unsigned timeout)
{
#if TPORT_SNI
  tport_sni_t *sni = tport_sni_get(self);

  if (!sni)
    return -1;

  sni->sni_callback = callback;
  sni->sni_magic = magic;
  sni->sni_timeout = timeout ? timeout : TPORT_SNI_TIMEOUT;

  if (!callback) {
    /* Nobody is going to answer: go on with the listener's certificate */
    tport_sni_wait_t *w;

    for (w = sni->sni_waits; w; w = w->w_next)
      w->w_deadline = su_now();
    tport_sni_arm(sni, 1);
  }

  return 0;
#else
  (void)self, (void)callback, (void)magic, (void)timeout;
  errno = ENOSYS;
  return -1;
#endif
}

/** Serve a certificate for every server name it is for.
 *
 * The names are the DNS names of the certificate's subjectAltName, or its
 * common name when it has none; a name like "*.example.com" serves the
 * names one level below example.com. A name served by another certificate
 * before is served by this one from now on. A handshake waiting for one
 * of the names goes on with it.
 *
 * @param self  transport master (or any of its transports)
 * @param pem   PEM text with the certificate, then any intermediate
 *              certificates, and the private key (not encrypted)
 * @param len   length of @a pem
 *
 * @return the number of names served with the certificate, or -1 upon an
 * error (no certificate, or a key that does not match it)
 *
 * @sa tport_sni_bind(), tport_sni_remove()
 */
int tport_sni_add(tport_t *self, char const *pem, size_t len)
{
#if TPORT_SNI
  tport_sni_t *sni = tport_sni_get(self);
  BIO *bio = NULL;
  X509 *leaf = NULL, *x;
  EVP_PKEY *key = NULL;
  SSL_CTX *ctx = NULL;
  GENERAL_NAMES *sans = NULL;
  char name[TPORT_SNI_NAME_MAX + 1];
  int i, n = 0, retval = -1;
  static unsigned char const sid[] = "sofia/tls/sni";

  if (!sni)
    return -1;

  if (!pem || len == 0 || len > INT_MAX) {
    errno = EINVAL;
    return -1;
  }

  tls_init();

  if (!(bio = BIO_new_mem_buf(pem, (int)len)) ||
      !(leaf = PEM_read_bio_X509(bio, NULL, NULL, NULL)) ||
      !(ctx = SSL_CTX_new(TLS_server_method())) ||
      SSL_CTX_use_certificate(ctx, leaf) != 1) {
    SU_DEBUG_1(("%s: no certificate\n", __func__));
    goto done;
  }

  /* The intermediate certificates follow the leaf */
  while ((x = PEM_read_bio_X509(bio, NULL, NULL, NULL))) {
    if (SSL_CTX_add0_chain_cert(ctx, x) != 1) {
      X509_free(x);
      goto done;
    }
  }
  ERR_clear_error();		/* The end of the PEM text */

  BIO_free(bio);
  if (!(bio = BIO_new_mem_buf(pem, (int)len)) ||
      !(key = PEM_read_bio_PrivateKey(bio, NULL, NULL, NULL)) ||
      SSL_CTX_use_PrivateKey(ctx, key) != 1 ||
      SSL_CTX_check_private_key(ctx) != 1) {
    SU_DEBUG_1(("%s: no private key for the certificate\n", __func__));
    goto done;
  }

  SSL_CTX_set_session_id_context(ctx, sid, sizeof sid - 1);

  if ((sans = X509_get_ext_d2i(leaf, NID_subject_alt_name, NULL, NULL))) {
    for (i = 0; i < sk_GENERAL_NAME_num(sans); i++) {
      GENERAL_NAME const *gn = sk_GENERAL_NAME_value(sans, i);

      if (gn->type != GEN_DNS)
	continue;

      if (tport_sni_name(name, sizeof name,
			 (char const *)ASN1_STRING_get0_data(gn->d.dNSName),
			 (size_t)ASN1_STRING_length(gn->d.dNSName)) &&
	  !memchr(ASN1_STRING_get0_data(gn->d.dNSName), '\0',
		  (size_t)ASN1_STRING_length(gn->d.dNSName))) {
	if (tport_sni_cert_set(sni, name, ctx) < 0)
	  goto done;
	n++;
      }
    }
  }
  else {
    X509_NAME *subject = X509_get_subject_name(leaf);
    int at = X509_NAME_get_index_by_NID(subject, NID_commonName, -1);
    ASN1_STRING *cn = at >= 0 ?
      X509_NAME_ENTRY_get_data(X509_NAME_get_entry(subject, at)) : NULL;

    if (cn && tport_sni_name(name, sizeof name,
			     (char const *)ASN1_STRING_get0_data(cn),
			     (size_t)ASN1_STRING_length(cn))) {
      if (tport_sni_cert_set(sni, name, ctx) < 0)
	goto done;
      n++;
    }
  }

  if (n == 0) {
    SU_DEBUG_1(("%s: the certificate names no server\n", __func__));
    goto done;
  }

  SU_DEBUG_5(("%s: serving %d name%s with a certificate\n",
	      __func__, n, n == 1 ? "" : "s"));

  tport_sni_arm(sni, 1);	/* Resume the handshakes waiting for them */

  retval = n;

 done:
  if (retval < 0)
    tls_log_errors(3, __func__, 0);
  GENERAL_NAMES_free(sans);
  EVP_PKEY_free(key);
  X509_free(leaf);
  BIO_free(bio);
  SSL_CTX_free(ctx);		/* The names hold their own references */

  if (retval < 0)
    errno = EINVAL;

  return retval;
#else
  (void)self, (void)pem, (void)len;
  errno = ENOSYS;
  return -1;
#endif
}

/** Answer a request for @a name: there is no certificate for it.
 *
 * A handshake waiting for it goes on with the listener's certificate, and
 * so do the next ones for 30 seconds, without asking again.
 *
 * @retval 0 when successful
 * @retval -1 upon an error
 *
 * @sa tport_sni_bind()
 */
int tport_sni_none(tport_t *self, char const *name)
{
#if TPORT_SNI
  tport_sni_t *sni = tport_sni_get(self);
  char lower[TPORT_SNI_NAME_MAX + 1];

  if (!sni)
    return -1;

  if (!name || !tport_sni_name(lower, sizeof lower, name, strlen(name))) {
    errno = EINVAL;
    return -1;
  }

  if (tport_sni_none_add(sni, lower) < 0)
    return -1;

  tport_sni_arm(sni, 1);

  return 0;
#else
  (void)self, (void)name;
  errno = ENOSYS;
  return -1;
#endif
}

/** Stop serving a server name with a certificate of its own.
 *
 * Connections already set up keep their certificate.
 *
 * @param self  transport master (or any of its transports)
 * @param name  the name, as tport_sni_add() took it from the certificate
 *              (for example "*.example.com"), or NULL for every name
 *
 * @return the number of names no longer served, or -1 upon an error
 */
int tport_sni_remove(tport_t *self, char const *name)
{
#if TPORT_SNI
  tport_master_t *mr = self ? self->tp_master : NULL;
  tport_sni_t *sni = mr ? mr->mr_sni : NULL;
  tport_sni_cert_t *c, **cc;
  char lower[TPORT_SNI_NAME_MAX + 1];
  int n = 0;

  if (!mr) {
    errno = EINVAL;
    return -1;
  }

  if (name && !tport_sni_name(lower, sizeof lower, name, strlen(name))) {
    errno = EINVAL;
    return -1;
  }

  if (!sni)
    return 0;

  for (cc = &sni->sni_certs; (c = *cc);) {
    if (!name || strcmp(c->c_name, lower) == 0) {
      *cc = c->c_next;
      SSL_CTX_free(c->c_ctx);
      su_free(sni->sni_home, c->c_name);
      su_free(sni->sni_home, c);
      n++;
    }
    else
      cc = &c->c_next;
  }

  return n;
#else
  (void)self, (void)name;
  errno = ENOSYS;
  return -1;
#endif
}

/** Is a server name served with a certificate of its own?
 *
 * @param self  transport master (or any of its transports)
 * @param name  the server name
 *
 * @retval 1 if a certificate given with tport_sni_add() serves @a name
 * @retval 0 if none does: a client asking for it gets the listener's
 * @retval -1 upon an error
 */
int tport_sni_served(tport_t const *self, char const *name)
{
#if TPORT_SNI
  tport_master_t const *mr = self ? self->tp_master : NULL;
  char lower[TPORT_SNI_NAME_MAX + 1];

  if (!mr || !name ||
      !tport_sni_name(lower, sizeof lower, name, strlen(name))) {
    errno = EINVAL;
    return -1;
  }

  return mr->mr_sni && tport_sni_find(mr->mr_sni, lower) ? 1 : 0;
#else
  (void)self, (void)name;
  errno = ENOSYS;
  return -1;
#endif
}
