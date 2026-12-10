/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli
-/
import VOA.Maintained.Examples.AffineGeneral.F4Table

set_option linter.style.longLine false

/-!
# Coroots commute in `𝔣₄`, `32 ≤ α < 48`
-/

set_option maxRecDepth 100000

namespace VOA.AffineGeneral.SCLie

theorem f4RC_hhb2 : ∀ α : Fin f4Data.nr, 32 ≤ α.val → α.val < 48 → ∀ β, zeroL (brL f4T (hL f4T f4Data α) (hL f4T f4Data β)) = true := by decide +kernel

end VOA.AffineGeneral.SCLie
