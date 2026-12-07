import Lake
open Lake DSL

package «ea-lejepa-lean» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.28.0"

-- LeJEPA PR 2, the public revision used by HermiteMehler.
require lejepa from git
  "https://github.com/Zetetic-Dhruv/lejepa-identifiability" @ "c0025e9792f1a994b5f5f9c591180af6f413cefe" / "lean"

@[default_target]
lean_lib EaLejepa where

@[default_target]
lean_lib HermiteBridge where

@[default_target]
lean_lib HermiteMehler where
