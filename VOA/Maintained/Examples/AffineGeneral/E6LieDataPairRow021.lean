/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli
-/
import VOA.Maintained.Examples.AffineGeneral.E6LieDataTab

/-! A fixed-column dual-pairing certificate. -/
set_option maxRecDepth 100000

namespace VOA.AffineGeneral.SCLie

theorem e6_pair_row_021 :
    (decide (e6D 21 ≠ 0) && inRange 78 (e6dl 21) &&
      (List.range 78).all (fun i => formV e6Gm [(i, 1)] (e6dl 21) ==
        if i = 21 then e6D 21 else 0)) = true := by
  decide +kernel

end VOA.AffineGeneral.SCLie
