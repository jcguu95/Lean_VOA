/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli
-/
import VOA.Maintained.Examples.AffineGeneral.E6Table

set_option linter.style.longLine false

/-!
# Coroot action on root vectors of `𝔢₆`, `48 ≤ α < 72`
-/

set_option maxRecDepth 100000

namespace VOA.AffineGeneral.SCLie

theorem e6RC_hbe2 : ∀ α : Fin e6Data.nr, 48 ≤ α.val → α.val < 72 → ∀ β, zeroL (brL e6T (hL e6T e6Data α) (eL e6Data β) ++ scale (-(e6Data.pairT α β)) (eL e6Data β)) = true := by decide +kernel

end VOA.AffineGeneral.SCLie
