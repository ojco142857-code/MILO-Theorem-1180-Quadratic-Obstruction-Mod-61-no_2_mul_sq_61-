import Lake
open Lake DSL

package «Teorema1180No2MulSq61» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema1180No2MulSq61» where
  roots := #[`Teorema1180No2MulSq61, `Teorema1180No2MulSq61Verificado]
