import Lake
open Lake DSL

package «lean-loeb» where
  leanOptions := #[⟨`autoImplicit, false⟩]

/- Foundation has no release tags; pinned by commit (master, 2026-07-02,
   Lean v4.29.0). The Löb/incompleteness dependency cone at this rev is
   sorry-free and axiom-free in the parametric form used here. -/
require Foundation from git
  "https://github.com/FormalizedFormalLogic/Foundation" @
  "947950e8cdc6435cf118fb529a6b7528d513768f"

@[default_target]
lean_lib «Loeb» where
  srcDir := "."

@[default_target]
lean_lib «Audit» where
  srcDir := "."
