import Lake
open System Lake DSL

package «constructive-crypto» where
  version := v!"0.1.0"
  description := "Constructive reduction proofs in cryptography for Lean 4 (inspired by Bernstein–Lange 2012/318 B.4/B.6/B.7 with Hopscotch feature parity)"
  keywords := #["cryptography", "constructive", "reductions", "game-hopping", "verification"]
  license := "MIT"
  readmeFile := "README.md"
  testDriver := "constructive_crypto_test"
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`weak.warningAsError, true⟩
  ]

@[default_target]
lean_lib «ConstructiveCrypto» where

lean_exe constructive_crypto_test where
  root := `Main
