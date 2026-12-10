import Lake
open Lake DSL

/-!
The manual is a sibling Lake package: it requires `constructive-reductions` by local path (`".."`),
while the root library requires nothing of `doc/`. `lake build` at the repository root is
therefore completely untouched by Verso or its dependencies.
-/

require verso from git "https://github.com/ma2bd/verso"
  @ "mb/keyboard-page-navigation-v4.36.0"
require «constructive-reductions» from ".."

package doc where
  reservoir := false
  leanOptions := #[
    ⟨`pp.rawOnError, true⟩,
    ⟨`weak.warningAsError, true⟩,
    ⟨`weak.verso.docstring.allowMissing, false⟩,
    ⟨`weak.verso.docstring.showPropDefs, true⟩,
    ⟨`weak.verso.docstring.showTypeDefs, true⟩
  ]

lean_lib Doc where
  roots := #[`Doc]

@[default_target]
lean_exe doc where
  root := `Main
  supportInterpreter := true
