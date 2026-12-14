/* The C side of the codec ABI (add-query-codec design D9).
 *
 * Plain C signatures over the `@[export metastrudel_*_impl]` functions of
 * `Metastrudel.Export`. No `lean_object*` crosses this file's public
 * functions: a request is copied into a Lean ByteArray, and the response (one
 * status byte, then payloads in the wire format) is copied into a malloc'd
 * buffer that the caller frees with `metastrudel_buf_free`.
 *
 * Lifecycle: Uninitialised -> Ready -> Finalised, never back. `init` in Ready
 * and `finalize` in Finalised do nothing; `init` when Finalised, `finalize`
 * when Uninitialised, and every codec call outside Ready return status 3.
 * `abi_version` and `buf_free` work in every state.
 */
#include <lean/lean.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

enum { ST_UNINIT = 0, ST_READY = 1, ST_FINALISED = 2 };
enum { S_OK = 0, S_MALFORMED = 2, S_NOT_READY = 3, S_INTERNAL = 4 };

/* A request is at most 64 MiB (Wire.lean `maxRequest`); refused before Lean runs. */
#define MAX_REQUEST (64u * 1024u * 1024u)

extern void lean_initialize(void);
extern void lean_initialize_thread(void);
/* Lake mangles the package name "Metastrudel" into the module initializer's symbol. */
extern lean_object *initialize_Metastrudel_Metastrudel_Export(uint8_t builtin);

extern uint32_t metastrudel_abi_version_impl(lean_object *unit);
extern lean_object *metastrudel_encode_impl(lean_object *req);
extern lean_object *metastrudel_decode_impl(lean_object *req);
extern lean_object *metastrudel_clauses_impl(lean_object *req);
extern lean_object *metastrudel_heads_impl(lean_object *req);
extern lean_object *metastrudel_retract_impl(lean_object *req);
extern lean_object *metastrudel_parse_impl(lean_object *req);
extern lean_object *metastrudel_print_impl(lean_object *req);
extern lean_object *metastrudel_echo_impl(lean_object *req);
extern lean_object *metastrudel_solve_start_impl(lean_object *req);
extern lean_object *metastrudel_solve_slice_impl(lean_object *req);
extern lean_object *metastrudel_solve_drop_impl(lean_object *req);
extern lean_object *metastrudel_solve_start_lf_impl(lean_object *req);
extern lean_object *metastrudel_solve_lf_impl(lean_object *req);
extern lean_object *metastrudel_frontend_names_impl(lean_object *req);
extern lean_object *metastrudel_frontend_print_impl(lean_object *req);
extern lean_object *metastrudel_frontend_compile_impl(lean_object *req);
extern lean_object *metastrudel_frontend_render_impl(lean_object *req);
extern lean_object *metastrudel_frontend_assemble_impl(lean_object *req);
extern lean_object *metastrudel_cert_build_impl(lean_object *req);
extern lean_object *metastrudel_cert_check_impl(lean_object *req);
extern lean_object *metastrudel_elpi_judge_impl(lean_object *req);

static atomic_int state = ST_UNINIT;
static pthread_mutex_t lifecycle = PTHREAD_MUTEX_INITIALIZER;
static _Thread_local int thread_ready = 0;

static void ensure_thread(void) {
    if (!thread_ready) {
        lean_initialize_thread();
        thread_ready = 1;
    }
}

/* The ABI version of this library. Safe in every state: it touches no Lean object. */
uint32_t metastrudel_abi_version(void) {
    return metastrudel_abi_version_impl(lean_box(0));
}

// @tg: implements:: [[openspec:query-codec#Lean runtime lifecycle]]
int32_t metastrudel_init(void) {
    pthread_mutex_lock(&lifecycle);
    int s = atomic_load(&state);
    int32_t rc = S_OK;
    if (s == ST_UNINIT) {
        lean_initialize();
        lean_init_task_manager();
        lean_object *res = initialize_Metastrudel_Metastrudel_Export(1);
        if (lean_io_result_is_ok(res)) {
            lean_dec(res);
            lean_io_mark_end_initialization();
            thread_ready = 1;
            atomic_store(&state, ST_READY);
        } else {
            lean_dec(res);
            rc = S_INTERNAL;
        }
    } else if (s == ST_FINALISED) {
        rc = S_NOT_READY;
    }
    pthread_mutex_unlock(&lifecycle);
    return rc;
}

/* Marks the runtime finalised. The Lean runtime is not torn down, because it
 * cannot be restarted in one process; every later codec call returns status 3. */
int32_t metastrudel_finalize(void) {
    pthread_mutex_lock(&lifecycle);
    int s = atomic_load(&state);
    int32_t rc = S_OK;
    if (s == ST_READY) atomic_store(&state, ST_FINALISED);
    else if (s == ST_UNINIT) rc = S_NOT_READY;
    pthread_mutex_unlock(&lifecycle);
    return rc;
}

void metastrudel_buf_free(uint8_t *buf) { free(buf); }

typedef lean_object *(*impl_fn)(lean_object *);

static int32_t call(impl_fn f, const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    *out = NULL;
    *out_len = 0;
    if (atomic_load(&state) != ST_READY) return S_NOT_READY;
    if (len > MAX_REQUEST || (len > 0 && req == NULL)) return S_MALFORMED;
    ensure_thread();
    lean_object *arr = lean_alloc_sarray(1, len, len);
    if (len > 0) memcpy(lean_sarray_cptr(arr), req, len);
    lean_object *res = f(arr); /* consumes arr */
    if (!lean_io_result_is_ok(res)) {
        lean_dec(res);
        return S_INTERNAL;
    }
    lean_object *bytes = lean_io_result_get_value(res);
    size_t n = lean_sarray_size(bytes);
    if (n == 0) {
        lean_dec(res);
        return S_INTERNAL;
    }
    const uint8_t *p = lean_sarray_cptr(bytes);
    int32_t status = p[0];
    if (n > 1) {
        uint8_t *buf = malloc(n - 1);
        if (buf == NULL) {
            lean_dec(res);
            return S_INTERNAL;
        }
        memcpy(buf, p + 1, n - 1);
        *out = buf;
        *out_len = n - 1;
    }
    lean_dec(res);
    return status;
}

int32_t metastrudel_encode(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_encode_impl, req, len, out, out_len);
}

int32_t metastrudel_decode(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_decode_impl, req, len, out, out_len);
}

int32_t metastrudel_clauses(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_clauses_impl, req, len, out, out_len);
}

int32_t metastrudel_heads(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_heads_impl, req, len, out, out_len);
}

int32_t metastrudel_parse(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_parse_impl, req, len, out, out_len);
}

int32_t metastrudel_print(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_print_impl, req, len, out, out_len);
}

int32_t metastrudel_retract(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_retract_impl, req, len, out, out_len);
}

int32_t metastrudel_echo(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_echo_impl, req, len, out, out_len);
}

/* The host callback of a solve (task 6.4): Lean's `hostCall` calls the function the Rust
 * reasoner registered, `cb(ctx, kind, req, len, &out, &out_len)`, which returns a malloc'd
 * `[status][body]` buffer; the answer is copied into a ByteArray and the buffer freed. */
typedef int32_t (*metastrudel_host_cb)(size_t ctx, uint8_t kind, const uint8_t *req, size_t len,
                                       uint8_t **out, size_t *out_len);

lean_obj_res metastrudel_host_call(size_t cb, size_t ctx, uint8_t kind, b_lean_obj_arg req,
                                   lean_obj_arg w) {
    (void)w;
    uint8_t *out = NULL;
    size_t out_len = 0;
    if (cb == 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("no host callback")));
    }
    int32_t rc = ((metastrudel_host_cb)cb)(ctx, kind, lean_sarray_cptr(req), lean_sarray_size(req),
                                           &out, &out_len);
    if (rc != 0 || out == NULL) {
        if (out) free(out);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("the host callback failed")));
    }
    lean_object *arr = lean_alloc_sarray(1, out_len, out_len);
    memcpy(lean_sarray_cptr(arr), out, out_len);
    free(out);
    return lean_io_result_mk_ok(arr);
}

int32_t metastrudel_solve_start(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_solve_start_impl, req, len, out, out_len);
}

int32_t metastrudel_solve_slice(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_solve_slice_impl, req, len, out, out_len);
}

int32_t metastrudel_solve_start_lf(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_solve_start_lf_impl, req, len, out, out_len);
}

int32_t metastrudel_solve_lf(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_solve_lf_impl, req, len, out, out_len);
}

int32_t metastrudel_solve_drop(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_solve_drop_impl, req, len, out, out_len);
}

int32_t metastrudel_frontend_names(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_frontend_names_impl, req, len, out, out_len);
}

int32_t metastrudel_frontend_compile(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_frontend_compile_impl, req, len, out, out_len);
}

int32_t metastrudel_frontend_print(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_frontend_print_impl, req, len, out, out_len);
}

int32_t metastrudel_frontend_render(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_frontend_render_impl, req, len, out, out_len);
}

int32_t metastrudel_frontend_assemble(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_frontend_assemble_impl, req, len, out, out_len);
}

int32_t metastrudel_cert_build(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_cert_build_impl, req, len, out, out_len);
}

int32_t metastrudel_cert_check(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_cert_check_impl, req, len, out, out_len);
}

int32_t metastrudel_elpi_judge(const uint8_t *req, size_t len, uint8_t **out, size_t *out_len) {
    return call(metastrudel_elpi_judge_impl, req, len, out, out_len);
}
