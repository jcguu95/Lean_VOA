/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli
-/
import VOA.Maintained.Examples.AffineGeneral.G2Table

set_option linter.style.longLine false

/-!
# Root separation for `𝔤₂`, `4 ≤ α < 8`
-/

set_option maxRecDepth 100000

namespace VOA.AffineGeneral.SCLie

theorem g2RC_sep1 : ∀ α : Fin g2Data.nr, 4 ≤ α.val → α.val < 8 → ∀ β, α ≠ β → ∃ γ, g2Data.pairT γ α ≠ g2Data.pairT γ β := by decide +kernel

end VOA.AffineGeneral.SCLie
