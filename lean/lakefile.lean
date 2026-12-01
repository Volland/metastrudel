import Lake
open Lake DSL

package Metastrudel where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib Metastrudel where

lean_exe «metastrudel-ref» where
  root := `Metastrudel.Ref
