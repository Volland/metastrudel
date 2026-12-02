/* The C side of the codec ABI (add-query-codec design D9).
 *
 * Plain C signatures over the `@[export metastrudel_*_impl]` functions of
 * `Metastrudel.Export`; no `lean_object*` crosses this file's public
 * functions. Task 1.1 exports the ABI version only; task 4.3 adds the runtime
 * lifecycle (init, finalize) and the codec entry points over byte buffers.
 */
#include <lean/lean.h>
#include <stdint.h>

extern uint32_t metastrudel_abi_version_impl(lean_object *unit);

/* The ABI version of this library. Safe before init: it touches no Lean object. */
uint32_t metastrudel_abi_version(void) {
    return metastrudel_abi_version_impl(lean_box(0));
}
