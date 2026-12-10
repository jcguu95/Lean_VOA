/- Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved. -/
import VOA.Maintained.Examples.Examples.TripletWpTwoZhuSparseL22ModeB3Collect

/-! # Sparse normal-order data for mode 4 of the second L22 circle -/

namespace VOA.LatGen.WpTwoZhuSparseCompute
open VOA.SparseRational
open VOA.LatGen.WpTwoAMSparseCompute
set_option maxRecDepth 100000

def l22BMode4FirstSparseQ (m : ℤ) : SparseRational.Poly ℕ :=
  scaleQ (1669 / 128) (scaleQ 1
    (virModeSparseQ m (6 + m).toNat
      (virModeSparseQ (-1 - m) 5 (reifyVirWordSparseQ [3, 2]))))

def l22BMode4SecondSparseQ (m : ℤ) : SparseRational.Poly ℕ :=
  scaleQ (1669 / 128) (scaleQ 1
    (virModeSparseQ (-1 - m) (5 - m).toNat
      (virModeSparseQ m 5 (reifyVirWordSparseQ [3, 2]))))

macro "close_l22_b4_summand" : tactic => `(tactic|
  (norm_num (config := { maxSteps := 1000000 })
      [l22BMode4FirstNeg6ExpectedQ,
      l22BMode4FirstNeg5ExpectedQ,
      l22BMode4FirstNeg4ExpectedQ,
      l22BMode4FirstNeg3ExpectedQ,
      l22BMode4FirstNeg2ExpectedQ,
      l22BMode4SecondNeg1ExpectedQ,
      l22BMode4Second0ExpectedQ,
      l22BMode4Second1ExpectedQ,
      l22BMode4Second2ExpectedQ,
      l22BMode4Second3ExpectedQ,
      l22BMode4Second4ExpectedQ,
      l22BMode4Second5ExpectedQ, vir32ExpectedQ,
      virModeSparseQ, omegaSparseQ, voaModeActSparseQ, zhuStateActSparseQ,
      aWordActSparseQ, aWordWeightQ, sumSparseIcc, intIccListQ, natRangeQ,
      aFieldActSparseQ, aFieldActMonomialQ, aFieldModeQ, aFieldCoeffQ,
      annihilateRawQ, prependRawQ, scaleRawQ, bindQ, sumQ, addQ, scaleQ,
      normalizeQ, insertQ, sortWord, insertVar, insertSorted, compareWord,
      List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, Function.comp_apply, Int.toNat]))

end VOA.LatGen.WpTwoZhuSparseCompute
