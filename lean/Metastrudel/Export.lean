import Metastrudel.Codec
import Metastrudel.Wire

/-!
# The codec ABI exports

The only module with `@[export]` ([[openspec:query-codec#Codec exported over the C ABI]]).
The C shim `lean/ffi/metastrudel.c` wraps each `metastrudel_*_impl` function in
a plain C signature over byte buffers (design D9). Task 1.1 exports the ABI
version only; task 4.3 adds parse, print, encode, decode, clauses, retract and
echo.
-/
namespace Metastrudel.Export

/-- The ABI version the shim and `metastrudel-lean-sys` check at load. -/
def abiVersion : UInt32 := 1

@[export metastrudel_abi_version_impl]
def abiVersionImpl (_ : Unit) : UInt32 := abiVersion

end Metastrudel.Export
