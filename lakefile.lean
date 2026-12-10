import Lake
open Lake DSL

package birch_swinnerton_dyer_37a1 where
  -- keep package name exactly as repo (37a1 tree)

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib Towers where
  srcDir := "."
  globs := #[.one `Towers, .one `Descent37Cert, .one `OmegaCert37A1]
