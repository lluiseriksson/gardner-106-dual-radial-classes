import Lake
open Lake DSL

package gardner106 where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_lib Gardner106 where
