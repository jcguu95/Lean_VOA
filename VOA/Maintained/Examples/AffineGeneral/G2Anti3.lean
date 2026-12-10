/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli
-/
import VOA.Maintained.Examples.AffineGeneral.G2Table

set_option linter.style.longLine false

/-!
# Antisymmetry of `𝔤₂`, rows `10 ≤ i < 14`
-/

set_option maxRecDepth 100000

namespace VOA.AffineGeneral.SCLie

theorem g2_anti3 : antiChunk g2T 14 10 14 = true := by decide +kernel

end VOA.AffineGeneral.SCLie
