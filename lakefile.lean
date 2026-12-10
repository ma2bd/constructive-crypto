import Lake
open System Lake DSL

package «constructive-reductions» where
  version := v!"0.1.0"
  description := "Executable, machine-checked cryptographic security reductions in Lean 4."
  keywords := #["cryptography", "constructive", "reductions", "game-hopping", "verification"]
  license := "MIT"
  readmeFile := "README.md"
  testDriver := "constructive_reductions_test"
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`weak.warningAsError, true⟩
  ]

@[default_target]
lean_lib «ConstructiveReductions» where

lean_exe constructive_reductions_test where
  root := `Main
