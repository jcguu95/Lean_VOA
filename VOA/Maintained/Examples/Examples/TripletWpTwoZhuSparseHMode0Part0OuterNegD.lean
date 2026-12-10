/- Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved. -/
import VOA.Maintained.Examples.Examples.TripletWpTwoZhuSparseHMode0Part0OuterNegC

/-! # Last negative outer mode of the lowest cubic H branch -/

namespace VOA.LatGen.WpTwoZhuSparseCompute

set_option maxHeartbeats 1000000 in
-- One independently normalized summand of the finite outer-mode expansion.
theorem hMode0Part0OuterNeg1_eq :
    hMode0Part0OuterSparseQ (-1) = hMode0Part0OuterN1ExpectedQ := by
  close_h_mode0_part0_outer

end VOA.LatGen.WpTwoZhuSparseCompute

section AxiomAudit
#print axioms VOA.LatGen.WpTwoZhuSparseCompute.hMode0Part0OuterNeg1_eq
end AxiomAudit
