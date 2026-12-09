import Lake
open Lake DSL

package VOA where
  version := v!"0.1.0"
  keywords := #["math"]
  -- The VOA sources use the legacy format alongside module-based Mathlib imports.
  allowNonModules := true
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`maxSynthPendingDepth, .ofNat 3⟩
  ]

require "leanprover-community" / "mathlib" @ git "9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52"

@[default_target]
lean_lib VOA where
  allowNonModules := true

