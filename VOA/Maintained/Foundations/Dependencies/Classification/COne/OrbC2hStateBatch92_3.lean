import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hDirectNeutral
import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hScalePieces
import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hAssemble
import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hStateBatch92_1
import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hStateNode8
import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hBounded
set_option maxSynthPendingDepth 3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option linter.style.longLine false
namespace VOA.Classification.COne.OrbC2h
open VOA VOA.LatGen VOA.LatGen.Triplet VOA.SparseRational PlusC2Eval PlusUnitary
  PlusC2 OrbC2c OrbC2e OrbC2f OrbC2g LatMod

def node92Piece48Input_sector0 : RawPoly ℕ := [(480/13, [1, 13])]

def node92Piece48Input : SectorVector := [(0, node92Piece48Input_sector0)]
def node92Piece48Output_sector0_chunk0 : RawPoly ℕ := [(1920/13, [1, 1, 1, 1, 5, 13]), (5760/13, [1, 1, 1, 2, 4, 13]), (2880/13, [1, 1, 1, 3, 3, 13]), (5760, [1, 1, 1, 19]), (5760/13, [1, 1, 2, 2, 3, 13]), (11520, [1, 1, 2, 18]), (11520, [1, 1, 3, 17]), (11520, [1, 1, 4, 16]), (11520, [1, 1, 5, 15]), (11520, [1, 1, 6, 14]), (141120/13, [1, 1, 7, 13]), (11520, [1, 1, 8, 12]), (11520, [1, 1, 9, 11]), (5760, [1, 1, 10, 10]), (480/13, [1, 2, 2, 2, 2, 13]), (5760, [1, 2, 2, 17]), (11520, [1, 2, 3, 16]), (11520, [1, 2, 4, 15]), (11520, [1, 2, 5, 14]), (158880/13, [1, 2, 6, 13]), (11520, [1, 2, 7, 12]), (11520, [1, 2, 8, 11]), (11520, [1, 2, 9, 10]), (5760, [1, 3, 3, 15])]

def node92Piece48Output_sector0_chunk1 : RawPoly ℕ := [(11520, [1, 3, 4, 14]), (166080/13, [1, 3, 5, 13]), (11520, [1, 3, 6, 12]), (11520, [1, 3, 7, 11]), (11520, [1, 3, 8, 10]), (5760, [1, 3, 9, 9]), (6480, [1, 4, 4, 13]), (11520, [1, 4, 5, 12]), (11520, [1, 4, 6, 11]), (11520, [1, 4, 7, 10]), (11520, [1, 4, 8, 9]), (5760, [1, 5, 5, 11]), (11520, [1, 5, 6, 10]), (11520, [1, 5, 7, 9]), (5760, [1, 5, 8, 8]), (5760, [1, 6, 6, 9]), (11520, [1, 6, 7, 8]), (1920, [1, 7, 7, 7]), (-674880, [1, 21]), (5760/13, [2, 2, 5, 13]), (11520/13, [2, 3, 4, 13]), (11520, [2, 20]), (1920/13, [3, 3, 3, 13]), (11520, [3, 19])]

def node92Piece48Output_sector0_chunk2 : RawPoly ℕ := [(11520, [4, 18]), (11520, [5, 17]), (11520, [6, 16]), (11520, [7, 15]), (11520, [8, 14]), (96960/13, [9, 13]), (11520, [10, 12]), (5760, [11, 11])]

def node92Piece48Output_sector0 : RawPoly ℕ := [node92Piece48Output_sector0_chunk0, node92Piece48Output_sector0_chunk1, node92Piece48Output_sector0_chunk2].flatten

def node92Piece48Output : SectorVector := [(0, node92Piece48Output_sector0)]

def node92Piece48UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 13])]

def node92Piece48UnitInput_sector0 : RawPoly ℕ := [node92Piece48UnitInput_sector0_chunk0].flatten

def node92Piece48UnitInput : SectorVector := [(0, node92Piece48UnitInput_sector0)]

def node92Piece48UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 5, 13]), (12, [1, 1, 1, 2, 4, 13]), (6, [1, 1, 1, 3, 3, 13]), (156, [1, 1, 1, 19]), (12, [1, 1, 2, 2, 3, 13]), (312, [1, 1, 2, 18]), (312, [1, 1, 3, 17]), (312, [1, 1, 4, 16]), (312, [1, 1, 5, 15]), (312, [1, 1, 6, 14]), (294, [1, 1, 7, 13]), (312, [1, 1, 8, 12]), (312, [1, 1, 9, 11]), (156, [1, 1, 10, 10]), (1, [1, 2, 2, 2, 2, 13]), (156, [1, 2, 2, 17]), (312, [1, 2, 3, 16]), (312, [1, 2, 4, 15]), (312, [1, 2, 5, 14]), (331, [1, 2, 6, 13]), (312, [1, 2, 7, 12]), (312, [1, 2, 8, 11]), (312, [1, 2, 9, 10]), (156, [1, 3, 3, 15])]

def node92Piece48UnitOutput_sector0_chunk1 : RawPoly ℕ := [(312, [1, 3, 4, 14]), (346, [1, 3, 5, 13]), (312, [1, 3, 6, 12]), (312, [1, 3, 7, 11]), (312, [1, 3, 8, 10]), (156, [1, 3, 9, 9]), (351/2, [1, 4, 4, 13]), (312, [1, 4, 5, 12]), (312, [1, 4, 6, 11]), (312, [1, 4, 7, 10]), (312, [1, 4, 8, 9]), (156, [1, 5, 5, 11]), (312, [1, 5, 6, 10]), (312, [1, 5, 7, 9]), (156, [1, 5, 8, 8]), (156, [1, 6, 6, 9]), (312, [1, 6, 7, 8]), (52, [1, 7, 7, 7]), (-18278, [1, 21]), (12, [2, 2, 5, 13]), (24, [2, 3, 4, 13]), (312, [2, 20]), (4, [3, 3, 3, 13]), (312, [3, 19])]

def node92Piece48UnitOutput_sector0_chunk2 : RawPoly ℕ := [(312, [4, 18]), (312, [5, 17]), (312, [6, 16]), (312, [7, 15]), (312, [8, 14]), (202, [9, 13]), (312, [10, 12]), (156, [11, 11])]

def node92Piece48UnitOutput_sector0 : RawPoly ℕ := [node92Piece48UnitOutput_sector0_chunk0, node92Piece48UnitOutput_sector0_chunk1, node92Piece48UnitOutput_sector0_chunk2].flatten

def node92Piece48UnitOutput : SectorVector := [(0, node92Piece48UnitOutput_sector0)]

theorem node92Piece48_check : neutralDirectS JR (-5) node92Piece48UnitInput = node92Piece48UnitOutput := by decide +kernel

theorem node92Piece48_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-5)
    (evaluate node92Piece48Input) = evaluate node92Piece48Output :=
  mode_of_scaled _ _ (480/13) node92Piece48UnitInput node92Piece48UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node92Piece48_check)

def node92Piece49Input_sector0 : RawPoly ℕ := [(-88, [2, 2, 2, 2, 2, 4])]

def node92Piece49Input : SectorVector := [(0, node92Piece49Input_sector0)]
def node92Piece49Output_sector0_chunk0 : RawPoly ℕ := [(-352, [1, 1, 1, 2, 2, 2, 2, 2, 4, 5]), (-1056, [1, 1, 2, 2, 2, 2, 2, 2, 4, 4]), (-528, [1, 1, 2, 2, 2, 2, 2, 3, 3, 4]), (-4224, [1, 1, 2, 2, 2, 2, 2, 10]), (-10560, [1, 1, 2, 2, 2, 2, 4, 8]), (-1056, [1, 2, 2, 2, 2, 2, 2, 2, 3, 4]), (-8448, [1, 2, 2, 2, 2, 2, 2, 9]), (-8448, [1, 2, 2, 2, 2, 2, 3, 8]), (-26928, [1, 2, 2, 2, 2, 2, 4, 7]), (-8448, [1, 2, 2, 2, 2, 2, 5, 6]), (-21120, [1, 2, 2, 2, 2, 3, 4, 6]), (-21120, [1, 2, 2, 2, 2, 4, 4, 5]), (-84480, [1, 2, 2, 2, 2, 13]), (-84480, [1, 2, 2, 2, 4, 11]), (-88, [2, 2, 2, 2, 2, 2, 2, 2, 2, 4]), (-4224, [2, 2, 2, 2, 2, 2, 2, 8]), (-8448, [2, 2, 2, 2, 2, 2, 3, 7]), (-18568, [2, 2, 2, 2, 2, 2, 4, 6]), (-4224, [2, 2, 2, 2, 2, 2, 5, 5]), (-4224, [2, 2, 2, 2, 2, 3, 3, 6]), (-30448, [2, 2, 2, 2, 2, 3, 4, 5]), (-12628, [2, 2, 2, 2, 2, 4, 4, 4]), (22880, [2, 2, 2, 2, 2, 12]), (-10560, [2, 2, 2, 2, 3, 3, 4, 4])]

def node92Piece49Output_sector0_chunk1 : RawPoly ℕ := [(-84480, [2, 2, 2, 2, 3, 11]), (-23760, [2, 2, 2, 2, 4, 10]), (-84480, [2, 2, 2, 2, 5, 9]), (-84480, [2, 2, 2, 2, 6, 8]), (-42240, [2, 2, 2, 2, 7, 7]), (-84480, [2, 2, 2, 3, 4, 9]), (-84480, [2, 2, 2, 4, 4, 8]), (-84480, [2, 2, 2, 4, 5, 7]), (-42240, [2, 2, 2, 4, 6, 6]), (-337920, [2, 2, 2, 16]), (-168960, [2, 2, 4, 14])]

def node92Piece49Output_sector0 : RawPoly ℕ := [node92Piece49Output_sector0_chunk0, node92Piece49Output_sector0_chunk1].flatten

def node92Piece49Output : SectorVector := [(0, node92Piece49Output_sector0)]

def node92Piece49UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [2, 2, 2, 2, 2, 4])]

def node92Piece49UnitInput_sector0 : RawPoly ℕ := [node92Piece49UnitInput_sector0_chunk0].flatten

def node92Piece49UnitInput : SectorVector := [(0, node92Piece49UnitInput_sector0)]

def node92Piece49UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 2, 2, 2, 2, 2, 4, 5]), (12, [1, 1, 2, 2, 2, 2, 2, 2, 4, 4]), (6, [1, 1, 2, 2, 2, 2, 2, 3, 3, 4]), (48, [1, 1, 2, 2, 2, 2, 2, 10]), (120, [1, 1, 2, 2, 2, 2, 4, 8]), (12, [1, 2, 2, 2, 2, 2, 2, 2, 3, 4]), (96, [1, 2, 2, 2, 2, 2, 2, 9]), (96, [1, 2, 2, 2, 2, 2, 3, 8]), (306, [1, 2, 2, 2, 2, 2, 4, 7]), (96, [1, 2, 2, 2, 2, 2, 5, 6]), (240, [1, 2, 2, 2, 2, 3, 4, 6]), (240, [1, 2, 2, 2, 2, 4, 4, 5]), (960, [1, 2, 2, 2, 2, 13]), (960, [1, 2, 2, 2, 4, 11]), (1, [2, 2, 2, 2, 2, 2, 2, 2, 2, 4]), (48, [2, 2, 2, 2, 2, 2, 2, 8]), (96, [2, 2, 2, 2, 2, 2, 3, 7]), (211, [2, 2, 2, 2, 2, 2, 4, 6]), (48, [2, 2, 2, 2, 2, 2, 5, 5]), (48, [2, 2, 2, 2, 2, 3, 3, 6]), (346, [2, 2, 2, 2, 2, 3, 4, 5]), (287/2, [2, 2, 2, 2, 2, 4, 4, 4]), (-260, [2, 2, 2, 2, 2, 12]), (120, [2, 2, 2, 2, 3, 3, 4, 4])]

def node92Piece49UnitOutput_sector0_chunk1 : RawPoly ℕ := [(960, [2, 2, 2, 2, 3, 11]), (270, [2, 2, 2, 2, 4, 10]), (960, [2, 2, 2, 2, 5, 9]), (960, [2, 2, 2, 2, 6, 8]), (480, [2, 2, 2, 2, 7, 7]), (960, [2, 2, 2, 3, 4, 9]), (960, [2, 2, 2, 4, 4, 8]), (960, [2, 2, 2, 4, 5, 7]), (480, [2, 2, 2, 4, 6, 6]), (3840, [2, 2, 2, 16]), (1920, [2, 2, 4, 14])]

def node92Piece49UnitOutput_sector0 : RawPoly ℕ := [node92Piece49UnitOutput_sector0_chunk0, node92Piece49UnitOutput_sector0_chunk1].flatten

def node92Piece49UnitOutput : SectorVector := [(0, node92Piece49UnitOutput_sector0)]

theorem node92Piece49_check : neutralDirectS JR (-5) node92Piece49UnitInput = node92Piece49UnitOutput := by decide +kernel

theorem node92Piece49_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-5)
    (evaluate node92Piece49Input) = evaluate node92Piece49Output :=
  mode_of_scaled _ _ (-88) node92Piece49UnitInput node92Piece49UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node92Piece49_check)

def node92Piece50Input_sector0 : RawPoly ℕ := [(-160/3, [2, 2, 2, 2, 3, 3])]

def node92Piece50Input : SectorVector := [(0, node92Piece50Input_sector0)]
def node92Piece50Output_sector0_chunk0 : RawPoly ℕ := [(-640/3, [1, 1, 1, 2, 2, 2, 2, 3, 3, 5]), (-640, [1, 1, 2, 2, 2, 2, 2, 3, 3, 4]), (-320, [1, 1, 2, 2, 2, 2, 3, 3, 3, 3]), (-3840, [1, 1, 2, 2, 2, 2, 3, 9]), (-5120, [1, 1, 2, 2, 2, 3, 3, 8]), (-640, [1, 2, 2, 2, 2, 2, 2, 3, 3, 3]), (-7680, [1, 2, 2, 2, 2, 2, 3, 8]), (-16320, [1, 2, 2, 2, 2, 3, 3, 7]), (-7680, [1, 2, 2, 2, 2, 3, 4, 6]), (-3840, [1, 2, 2, 2, 2, 3, 5, 5]), (-11520, [1, 2, 2, 2, 2, 13]), (-10240, [1, 2, 2, 2, 3, 3, 3, 6]), (-10240, [1, 2, 2, 2, 3, 3, 4, 5]), (-61440, [1, 2, 2, 2, 3, 12]), (-30720, [1, 2, 2, 3, 3, 11]), (-160/3, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3]), (-3840, [2, 2, 2, 2, 2, 2, 3, 7]), (-37600/3, [2, 2, 2, 2, 2, 3, 3, 6]), (-7680, [2, 2, 2, 2, 2, 3, 4, 5]), (-11520, [2, 2, 2, 2, 2, 12]), (-43840/3, [2, 2, 2, 2, 3, 3, 3, 5]), (-9360, [2, 2, 2, 2, 3, 3, 4, 4]), (640, [2, 2, 2, 2, 3, 11]), (-11520, [2, 2, 2, 2, 4, 10])]

def node92Piece50Output_sector0_chunk1 : RawPoly ℕ := [(-11520, [2, 2, 2, 2, 5, 9]), (-11520, [2, 2, 2, 2, 6, 8]), (-5760, [2, 2, 2, 2, 7, 7]), (-5120, [2, 2, 2, 3, 3, 3, 3, 4]), (-21760, [2, 2, 2, 3, 3, 10]), (-61440, [2, 2, 2, 3, 4, 9]), (-61440, [2, 2, 2, 3, 5, 8]), (-61440, [2, 2, 2, 3, 6, 7]), (-92160, [2, 2, 2, 16]), (-30720, [2, 2, 3, 3, 3, 9]), (-30720, [2, 2, 3, 3, 4, 8]), (-30720, [2, 2, 3, 3, 5, 7]), (-15360, [2, 2, 3, 3, 6, 6]), (-184320, [2, 2, 3, 15]), (-40960, [2, 3, 3, 14])]

def node92Piece50Output_sector0 : RawPoly ℕ := [node92Piece50Output_sector0_chunk0, node92Piece50Output_sector0_chunk1].flatten

def node92Piece50Output : SectorVector := [(0, node92Piece50Output_sector0)]

def node92Piece50UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [2, 2, 2, 2, 3, 3])]

def node92Piece50UnitInput_sector0 : RawPoly ℕ := [node92Piece50UnitInput_sector0_chunk0].flatten

def node92Piece50UnitInput : SectorVector := [(0, node92Piece50UnitInput_sector0)]

def node92Piece50UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 2, 2, 2, 2, 3, 3, 5]), (12, [1, 1, 2, 2, 2, 2, 2, 3, 3, 4]), (6, [1, 1, 2, 2, 2, 2, 3, 3, 3, 3]), (72, [1, 1, 2, 2, 2, 2, 3, 9]), (96, [1, 1, 2, 2, 2, 3, 3, 8]), (12, [1, 2, 2, 2, 2, 2, 2, 3, 3, 3]), (144, [1, 2, 2, 2, 2, 2, 3, 8]), (306, [1, 2, 2, 2, 2, 3, 3, 7]), (144, [1, 2, 2, 2, 2, 3, 4, 6]), (72, [1, 2, 2, 2, 2, 3, 5, 5]), (216, [1, 2, 2, 2, 2, 13]), (192, [1, 2, 2, 2, 3, 3, 3, 6]), (192, [1, 2, 2, 2, 3, 3, 4, 5]), (1152, [1, 2, 2, 2, 3, 12]), (576, [1, 2, 2, 3, 3, 11]), (1, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3]), (72, [2, 2, 2, 2, 2, 2, 3, 7]), (235, [2, 2, 2, 2, 2, 3, 3, 6]), (144, [2, 2, 2, 2, 2, 3, 4, 5]), (216, [2, 2, 2, 2, 2, 12]), (274, [2, 2, 2, 2, 3, 3, 3, 5]), (351/2, [2, 2, 2, 2, 3, 3, 4, 4]), (-12, [2, 2, 2, 2, 3, 11]), (216, [2, 2, 2, 2, 4, 10])]

def node92Piece50UnitOutput_sector0_chunk1 : RawPoly ℕ := [(216, [2, 2, 2, 2, 5, 9]), (216, [2, 2, 2, 2, 6, 8]), (108, [2, 2, 2, 2, 7, 7]), (96, [2, 2, 2, 3, 3, 3, 3, 4]), (408, [2, 2, 2, 3, 3, 10]), (1152, [2, 2, 2, 3, 4, 9]), (1152, [2, 2, 2, 3, 5, 8]), (1152, [2, 2, 2, 3, 6, 7]), (1728, [2, 2, 2, 16]), (576, [2, 2, 3, 3, 3, 9]), (576, [2, 2, 3, 3, 4, 8]), (576, [2, 2, 3, 3, 5, 7]), (288, [2, 2, 3, 3, 6, 6]), (3456, [2, 2, 3, 15]), (768, [2, 3, 3, 14])]

def node92Piece50UnitOutput_sector0 : RawPoly ℕ := [node92Piece50UnitOutput_sector0_chunk0, node92Piece50UnitOutput_sector0_chunk1].flatten

def node92Piece50UnitOutput : SectorVector := [(0, node92Piece50UnitOutput_sector0)]

theorem node92Piece50_check : neutralDirectS JR (-5) node92Piece50UnitInput = node92Piece50UnitOutput := by decide +kernel

theorem node92Piece50_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-5)
    (evaluate node92Piece50Input) = evaluate node92Piece50Output :=
  mode_of_scaled _ _ (-160/3) node92Piece50UnitInput node92Piece50UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node92Piece50_check)

def node92Piece51Input_sector0 : RawPoly ℕ := [(-180, [2, 2, 2, 8])]

def node92Piece51Input : SectorVector := [(0, node92Piece51Input_sector0)]
def node92Piece51Output_sector0_chunk0 : RawPoly ℕ := [(-720, [1, 1, 1, 2, 2, 2, 5, 8]), (-2160, [1, 1, 2, 2, 2, 2, 4, 8]), (-1080, [1, 1, 2, 2, 2, 3, 3, 8]), (-17280, [1, 1, 2, 2, 2, 14]), (-12960, [1, 1, 2, 2, 8, 8]), (-2160, [1, 2, 2, 2, 2, 2, 3, 8]), (-34560, [1, 2, 2, 2, 2, 13]), (-34560, [1, 2, 2, 2, 3, 12]), (-34560, [1, 2, 2, 2, 4, 11]), (-34560, [1, 2, 2, 2, 5, 10]), (-34560, [1, 2, 2, 2, 6, 9]), (-55080, [1, 2, 2, 2, 7, 8]), (-25920, [1, 2, 2, 3, 6, 8]), (-25920, [1, 2, 2, 4, 5, 8]), (-207360, [1, 2, 2, 17]), (-51840, [1, 2, 8, 11]), (-180, [2, 2, 2, 2, 2, 2, 2, 8]), (-17280, [2, 2, 2, 2, 2, 12]), (-34560, [2, 2, 2, 2, 3, 11]), (-34560, [2, 2, 2, 2, 4, 10]), (-34560, [2, 2, 2, 2, 5, 9]), (-46620, [2, 2, 2, 2, 6, 8]), (-17280, [2, 2, 2, 2, 7, 7]), (-17280, [2, 2, 2, 3, 3, 10])]

def node92Piece51Output_sector0_chunk1 : RawPoly ℕ := [(-34560, [2, 2, 2, 3, 4, 9]), (-62280, [2, 2, 2, 3, 5, 8]), (-34560, [2, 2, 2, 3, 6, 7]), (-31590, [2, 2, 2, 4, 4, 8]), (-34560, [2, 2, 2, 4, 5, 7]), (-17280, [2, 2, 2, 4, 6, 6]), (-17280, [2, 2, 2, 5, 5, 6]), (807840, [2, 2, 2, 16]), (-12960, [2, 2, 3, 3, 4, 8]), (-207360, [2, 2, 3, 15]), (-207360, [2, 2, 4, 14]), (-207360, [2, 2, 5, 13]), (-207360, [2, 2, 6, 12]), (-207360, [2, 2, 7, 11]), (-81000, [2, 2, 8, 10]), (-103680, [2, 2, 9, 9]), (-51840, [2, 3, 8, 9]), (-51840, [2, 4, 8, 8]), (-51840, [2, 5, 7, 8]), (-25920, [2, 6, 6, 8]), (-414720, [2, 20]), (-34560, [8, 14])]

def node92Piece51Output_sector0 : RawPoly ℕ := [node92Piece51Output_sector0_chunk0, node92Piece51Output_sector0_chunk1].flatten

def node92Piece51Output : SectorVector := [(0, node92Piece51Output_sector0)]

def node92Piece51UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [2, 2, 2, 8])]

def node92Piece51UnitInput_sector0 : RawPoly ℕ := [node92Piece51UnitInput_sector0_chunk0].flatten

def node92Piece51UnitInput : SectorVector := [(0, node92Piece51UnitInput_sector0)]

def node92Piece51UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 2, 2, 2, 5, 8]), (12, [1, 1, 2, 2, 2, 2, 4, 8]), (6, [1, 1, 2, 2, 2, 3, 3, 8]), (96, [1, 1, 2, 2, 2, 14]), (72, [1, 1, 2, 2, 8, 8]), (12, [1, 2, 2, 2, 2, 2, 3, 8]), (192, [1, 2, 2, 2, 2, 13]), (192, [1, 2, 2, 2, 3, 12]), (192, [1, 2, 2, 2, 4, 11]), (192, [1, 2, 2, 2, 5, 10]), (192, [1, 2, 2, 2, 6, 9]), (306, [1, 2, 2, 2, 7, 8]), (144, [1, 2, 2, 3, 6, 8]), (144, [1, 2, 2, 4, 5, 8]), (1152, [1, 2, 2, 17]), (288, [1, 2, 8, 11]), (1, [2, 2, 2, 2, 2, 2, 2, 8]), (96, [2, 2, 2, 2, 2, 12]), (192, [2, 2, 2, 2, 3, 11]), (192, [2, 2, 2, 2, 4, 10]), (192, [2, 2, 2, 2, 5, 9]), (259, [2, 2, 2, 2, 6, 8]), (96, [2, 2, 2, 2, 7, 7]), (96, [2, 2, 2, 3, 3, 10])]

def node92Piece51UnitOutput_sector0_chunk1 : RawPoly ℕ := [(192, [2, 2, 2, 3, 4, 9]), (346, [2, 2, 2, 3, 5, 8]), (192, [2, 2, 2, 3, 6, 7]), (351/2, [2, 2, 2, 4, 4, 8]), (192, [2, 2, 2, 4, 5, 7]), (96, [2, 2, 2, 4, 6, 6]), (96, [2, 2, 2, 5, 5, 6]), (-4488, [2, 2, 2, 16]), (72, [2, 2, 3, 3, 4, 8]), (1152, [2, 2, 3, 15]), (1152, [2, 2, 4, 14]), (1152, [2, 2, 5, 13]), (1152, [2, 2, 6, 12]), (1152, [2, 2, 7, 11]), (450, [2, 2, 8, 10]), (576, [2, 2, 9, 9]), (288, [2, 3, 8, 9]), (288, [2, 4, 8, 8]), (288, [2, 5, 7, 8]), (144, [2, 6, 6, 8]), (2304, [2, 20]), (192, [8, 14])]

def node92Piece51UnitOutput_sector0 : RawPoly ℕ := [node92Piece51UnitOutput_sector0_chunk0, node92Piece51UnitOutput_sector0_chunk1].flatten

def node92Piece51UnitOutput : SectorVector := [(0, node92Piece51UnitOutput_sector0)]

theorem node92Piece51_check : neutralDirectS JR (-5) node92Piece51UnitInput = node92Piece51UnitOutput := by decide +kernel

theorem node92Piece51_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-5)
    (evaluate node92Piece51Input) = evaluate node92Piece51Output :=
  mode_of_scaled _ _ (-180) node92Piece51UnitInput node92Piece51UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node92Piece51_check)

def node92Piece52Input_sector0 : RawPoly ℕ := [(-480/7, [2, 2, 3, 7])]

def node92Piece52Input : SectorVector := [(0, node92Piece52Input_sector0)]
def node92Piece52Output_sector0_chunk0 : RawPoly ℕ := [(-1920/7, [1, 1, 1, 2, 2, 3, 5, 7]), (-5760/7, [1, 1, 2, 2, 2, 3, 4, 7]), (-2880/7, [1, 1, 2, 2, 3, 3, 3, 7]), (-5760, [1, 1, 2, 2, 3, 13]), (-17280/7, [1, 1, 2, 2, 7, 9]), (-23040/7, [1, 1, 2, 3, 7, 8]), (-5760/7, [1, 2, 2, 2, 2, 3, 3, 7]), (-11520, [1, 2, 2, 2, 3, 12]), (-34560/7, [1, 2, 2, 2, 7, 8]), (-11520, [1, 2, 2, 3, 3, 11]), (-11520, [1, 2, 2, 3, 4, 10]), (-11520, [1, 2, 2, 3, 5, 9]), (-11520, [1, 2, 2, 3, 6, 8]), (-106560/7, [1, 2, 2, 3, 7, 7]), (-34560/7, [1, 2, 2, 4, 6, 7]), (-17280/7, [1, 2, 2, 5, 5, 7]), (-34560, [1, 2, 2, 17]), (-46080/7, [1, 2, 3, 3, 6, 7]), (-46080/7, [1, 2, 3, 4, 5, 7]), (-46080, [1, 2, 3, 16]), (-138240/7, [1, 2, 7, 12]), (-46080/7, [1, 3, 7, 11]), (-480/7, [2, 2, 2, 2, 2, 2, 3, 7]), (-5760, [2, 2, 2, 2, 3, 11])]

def node92Piece52Output_sector0_chunk1 : RawPoly ℕ := [(-17280/7, [2, 2, 2, 2, 7, 7]), (-11520, [2, 2, 2, 3, 3, 10]), (-11520, [2, 2, 2, 3, 4, 9]), (-11520, [2, 2, 2, 3, 5, 8]), (-135840/7, [2, 2, 2, 3, 6, 7]), (-34560/7, [2, 2, 2, 4, 5, 7]), (-34560, [2, 2, 2, 16]), (-5760, [2, 2, 3, 3, 3, 9]), (-11520, [2, 2, 3, 3, 4, 8]), (-148800/7, [2, 2, 3, 3, 5, 7]), (-5760, [2, 2, 3, 3, 6, 6]), (-84240/7, [2, 2, 3, 4, 4, 7]), (-11520, [2, 2, 3, 4, 5, 6]), (-1920, [2, 2, 3, 5, 5, 5]), (202560, [2, 2, 3, 15]), (-34560, [2, 2, 4, 14]), (-34560, [2, 2, 5, 13]), (-34560, [2, 2, 6, 12]), (-48960/7, [2, 2, 7, 11]), (-34560, [2, 2, 8, 10]), (-17280, [2, 2, 9, 9]), (-23040/7, [2, 3, 3, 3, 4, 7]), (-46080, [2, 3, 3, 14]), (-46080, [2, 3, 4, 13])]

def node92Piece52Output_sector0_chunk2 : RawPoly ℕ := [(-46080, [2, 3, 5, 12]), (-46080, [2, 3, 6, 11]), (-190080/7, [2, 3, 7, 10]), (-46080, [2, 3, 8, 9]), (-138240/7, [2, 4, 7, 9]), (-138240/7, [2, 5, 7, 8]), (-138240/7, [2, 6, 7, 7]), (-138240, [2, 20]), (-46080/7, [3, 3, 7, 9]), (-46080/7, [3, 4, 7, 8]), (-46080/7, [3, 5, 7, 7]), (-23040/7, [3, 6, 6, 7]), (-46080, [3, 19]), (-138240/7, [7, 15])]

def node92Piece52Output_sector0 : RawPoly ℕ := [node92Piece52Output_sector0_chunk0, node92Piece52Output_sector0_chunk1, node92Piece52Output_sector0_chunk2].flatten

def node92Piece52Output : SectorVector := [(0, node92Piece52Output_sector0)]

def node92Piece52UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [2, 2, 3, 7])]

def node92Piece52UnitInput_sector0 : RawPoly ℕ := [node92Piece52UnitInput_sector0_chunk0].flatten

def node92Piece52UnitInput : SectorVector := [(0, node92Piece52UnitInput_sector0)]

def node92Piece52UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 2, 2, 3, 5, 7]), (12, [1, 1, 2, 2, 2, 3, 4, 7]), (6, [1, 1, 2, 2, 3, 3, 3, 7]), (84, [1, 1, 2, 2, 3, 13]), (36, [1, 1, 2, 2, 7, 9]), (48, [1, 1, 2, 3, 7, 8]), (12, [1, 2, 2, 2, 2, 3, 3, 7]), (168, [1, 2, 2, 2, 3, 12]), (72, [1, 2, 2, 2, 7, 8]), (168, [1, 2, 2, 3, 3, 11]), (168, [1, 2, 2, 3, 4, 10]), (168, [1, 2, 2, 3, 5, 9]), (168, [1, 2, 2, 3, 6, 8]), (222, [1, 2, 2, 3, 7, 7]), (72, [1, 2, 2, 4, 6, 7]), (36, [1, 2, 2, 5, 5, 7]), (504, [1, 2, 2, 17]), (96, [1, 2, 3, 3, 6, 7]), (96, [1, 2, 3, 4, 5, 7]), (672, [1, 2, 3, 16]), (288, [1, 2, 7, 12]), (96, [1, 3, 7, 11]), (1, [2, 2, 2, 2, 2, 2, 3, 7]), (84, [2, 2, 2, 2, 3, 11])]

def node92Piece52UnitOutput_sector0_chunk1 : RawPoly ℕ := [(36, [2, 2, 2, 2, 7, 7]), (168, [2, 2, 2, 3, 3, 10]), (168, [2, 2, 2, 3, 4, 9]), (168, [2, 2, 2, 3, 5, 8]), (283, [2, 2, 2, 3, 6, 7]), (72, [2, 2, 2, 4, 5, 7]), (504, [2, 2, 2, 16]), (84, [2, 2, 3, 3, 3, 9]), (168, [2, 2, 3, 3, 4, 8]), (310, [2, 2, 3, 3, 5, 7]), (84, [2, 2, 3, 3, 6, 6]), (351/2, [2, 2, 3, 4, 4, 7]), (168, [2, 2, 3, 4, 5, 6]), (28, [2, 2, 3, 5, 5, 5]), (-2954, [2, 2, 3, 15]), (504, [2, 2, 4, 14]), (504, [2, 2, 5, 13]), (504, [2, 2, 6, 12]), (102, [2, 2, 7, 11]), (504, [2, 2, 8, 10]), (252, [2, 2, 9, 9]), (48, [2, 3, 3, 3, 4, 7]), (672, [2, 3, 3, 14]), (672, [2, 3, 4, 13])]

def node92Piece52UnitOutput_sector0_chunk2 : RawPoly ℕ := [(672, [2, 3, 5, 12]), (672, [2, 3, 6, 11]), (396, [2, 3, 7, 10]), (672, [2, 3, 8, 9]), (288, [2, 4, 7, 9]), (288, [2, 5, 7, 8]), (288, [2, 6, 7, 7]), (2016, [2, 20]), (96, [3, 3, 7, 9]), (96, [3, 4, 7, 8]), (96, [3, 5, 7, 7]), (48, [3, 6, 6, 7]), (672, [3, 19]), (288, [7, 15])]

def node92Piece52UnitOutput_sector0 : RawPoly ℕ := [node92Piece52UnitOutput_sector0_chunk0, node92Piece52UnitOutput_sector0_chunk1, node92Piece52UnitOutput_sector0_chunk2].flatten

def node92Piece52UnitOutput : SectorVector := [(0, node92Piece52UnitOutput_sector0)]

theorem node92Piece52_check : neutralDirectS JR (-5) node92Piece52UnitInput = node92Piece52UnitOutput := by decide +kernel

theorem node92Piece52_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-5)
    (evaluate node92Piece52Input) = evaluate node92Piece52Output :=
  mode_of_scaled _ _ (-480/7) node92Piece52UnitInput node92Piece52UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node92Piece52_check)

def node92Piece53Input_sector0 : RawPoly ℕ := [(-280, [2, 2, 4, 6])]

def node92Piece53Input : SectorVector := [(0, node92Piece53Input_sector0)]
def node92Piece53Output_sector0_chunk0 : RawPoly ℕ := [(-1120, [1, 1, 1, 2, 2, 4, 5, 6]), (-3360, [1, 1, 2, 2, 2, 4, 4, 6]), (-1680, [1, 1, 2, 2, 3, 3, 4, 6]), (-20160, [1, 1, 2, 2, 4, 12]), (-13440, [1, 1, 2, 2, 6, 10]), (-13440, [1, 1, 2, 4, 6, 8]), (-3360, [1, 2, 2, 2, 2, 3, 4, 6]), (-40320, [1, 2, 2, 2, 4, 11]), (-26880, [1, 2, 2, 2, 6, 9]), (-40320, [1, 2, 2, 3, 4, 10]), (-26880, [1, 2, 2, 3, 6, 8]), (-40320, [1, 2, 2, 4, 4, 9]), (-40320, [1, 2, 2, 4, 5, 8]), (-85680, [1, 2, 2, 4, 6, 7]), (-26880, [1, 2, 2, 5, 6, 6]), (-161280, [1, 2, 2, 17]), (-26880, [1, 2, 3, 4, 6, 6]), (-26880, [1, 2, 4, 4, 5, 6]), (-161280, [1, 2, 4, 15]), (-107520, [1, 2, 6, 13]), (-26880, [1, 4, 6, 11]), (-280, [2, 2, 2, 2, 2, 2, 4, 6]), (-20160, [2, 2, 2, 2, 4, 10]), (-13440, [2, 2, 2, 2, 6, 8])]

def node92Piece53Output_sector0_chunk1 : RawPoly ℕ := [(-40320, [2, 2, 2, 3, 4, 9]), (-26880, [2, 2, 2, 3, 6, 7]), (-40320, [2, 2, 2, 4, 4, 8]), (-40320, [2, 2, 2, 4, 5, 7]), (-59080, [2, 2, 2, 4, 6, 6]), (-13440, [2, 2, 2, 5, 5, 6]), (-161280, [2, 2, 2, 16]), (-20160, [2, 2, 3, 3, 4, 8]), (-13440, [2, 2, 3, 3, 6, 6]), (-40320, [2, 2, 3, 4, 4, 7]), (-96880, [2, 2, 3, 4, 5, 6]), (-161280, [2, 2, 3, 15]), (-40180, [2, 2, 4, 4, 4, 6]), (-20160, [2, 2, 4, 4, 5, 5]), (492240, [2, 2, 4, 14]), (-161280, [2, 2, 5, 13]), (72800, [2, 2, 6, 12]), (-161280, [2, 2, 7, 11]), (-161280, [2, 2, 8, 10]), (-80640, [2, 2, 9, 9]), (-13440, [2, 3, 3, 4, 4, 6]), (-161280, [2, 3, 4, 13]), (-107520, [2, 3, 6, 11]), (-161280, [2, 4, 4, 12])]

def node92Piece53Output_sector0_chunk2 : RawPoly ℕ := [(-161280, [2, 4, 5, 11]), (-110880, [2, 4, 6, 10]), (-161280, [2, 4, 7, 9]), (-80640, [2, 4, 8, 8]), (-107520, [2, 5, 6, 9]), (-107520, [2, 6, 6, 8]), (-53760, [2, 6, 7, 7]), (-645120, [2, 20]), (-26880, [3, 4, 6, 9]), (-26880, [4, 4, 6, 8]), (-26880, [4, 5, 6, 7]), (-13440, [4, 6, 6, 6]), (-161280, [4, 18]), (-107520, [6, 16])]

def node92Piece53Output_sector0 : RawPoly ℕ := [node92Piece53Output_sector0_chunk0, node92Piece53Output_sector0_chunk1, node92Piece53Output_sector0_chunk2].flatten

def node92Piece53Output : SectorVector := [(0, node92Piece53Output_sector0)]

def node92Piece53UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [2, 2, 4, 6])]

def node92Piece53UnitInput_sector0 : RawPoly ℕ := [node92Piece53UnitInput_sector0_chunk0].flatten

def node92Piece53UnitInput : SectorVector := [(0, node92Piece53UnitInput_sector0)]

def node92Piece53UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 2, 2, 4, 5, 6]), (12, [1, 1, 2, 2, 2, 4, 4, 6]), (6, [1, 1, 2, 2, 3, 3, 4, 6]), (72, [1, 1, 2, 2, 4, 12]), (48, [1, 1, 2, 2, 6, 10]), (48, [1, 1, 2, 4, 6, 8]), (12, [1, 2, 2, 2, 2, 3, 4, 6]), (144, [1, 2, 2, 2, 4, 11]), (96, [1, 2, 2, 2, 6, 9]), (144, [1, 2, 2, 3, 4, 10]), (96, [1, 2, 2, 3, 6, 8]), (144, [1, 2, 2, 4, 4, 9]), (144, [1, 2, 2, 4, 5, 8]), (306, [1, 2, 2, 4, 6, 7]), (96, [1, 2, 2, 5, 6, 6]), (576, [1, 2, 2, 17]), (96, [1, 2, 3, 4, 6, 6]), (96, [1, 2, 4, 4, 5, 6]), (576, [1, 2, 4, 15]), (384, [1, 2, 6, 13]), (96, [1, 4, 6, 11]), (1, [2, 2, 2, 2, 2, 2, 4, 6]), (72, [2, 2, 2, 2, 4, 10]), (48, [2, 2, 2, 2, 6, 8])]

def node92Piece53UnitOutput_sector0_chunk1 : RawPoly ℕ := [(144, [2, 2, 2, 3, 4, 9]), (96, [2, 2, 2, 3, 6, 7]), (144, [2, 2, 2, 4, 4, 8]), (144, [2, 2, 2, 4, 5, 7]), (211, [2, 2, 2, 4, 6, 6]), (48, [2, 2, 2, 5, 5, 6]), (576, [2, 2, 2, 16]), (72, [2, 2, 3, 3, 4, 8]), (48, [2, 2, 3, 3, 6, 6]), (144, [2, 2, 3, 4, 4, 7]), (346, [2, 2, 3, 4, 5, 6]), (576, [2, 2, 3, 15]), (287/2, [2, 2, 4, 4, 4, 6]), (72, [2, 2, 4, 4, 5, 5]), (-1758, [2, 2, 4, 14]), (576, [2, 2, 5, 13]), (-260, [2, 2, 6, 12]), (576, [2, 2, 7, 11]), (576, [2, 2, 8, 10]), (288, [2, 2, 9, 9]), (48, [2, 3, 3, 4, 4, 6]), (576, [2, 3, 4, 13]), (384, [2, 3, 6, 11]), (576, [2, 4, 4, 12])]

def node92Piece53UnitOutput_sector0_chunk2 : RawPoly ℕ := [(576, [2, 4, 5, 11]), (396, [2, 4, 6, 10]), (576, [2, 4, 7, 9]), (288, [2, 4, 8, 8]), (384, [2, 5, 6, 9]), (384, [2, 6, 6, 8]), (192, [2, 6, 7, 7]), (2304, [2, 20]), (96, [3, 4, 6, 9]), (96, [4, 4, 6, 8]), (96, [4, 5, 6, 7]), (48, [4, 6, 6, 6]), (576, [4, 18]), (384, [6, 16])]

def node92Piece53UnitOutput_sector0 : RawPoly ℕ := [node92Piece53UnitOutput_sector0_chunk0, node92Piece53UnitOutput_sector0_chunk1, node92Piece53UnitOutput_sector0_chunk2].flatten

def node92Piece53UnitOutput : SectorVector := [(0, node92Piece53UnitOutput_sector0)]

theorem node92Piece53_check : neutralDirectS JR (-5) node92Piece53UnitInput = node92Piece53UnitOutput := by decide +kernel

theorem node92Piece53_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-5)
    (evaluate node92Piece53Input) = evaluate node92Piece53Output :=
  mode_of_scaled _ _ (-280) node92Piece53UnitInput node92Piece53UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node92Piece53_check)

def node92Piece54Input_sector0 : RawPoly ℕ := [(-384/5, [2, 2, 5, 5])]

def node92Piece54Input : SectorVector := [(0, node92Piece54Input_sector0)]
def node92Piece54Output_sector0_chunk0 : RawPoly ℕ := [(-1536/5, [1, 1, 1, 2, 2, 5, 5, 5]), (-4608/5, [1, 1, 2, 2, 2, 4, 5, 5]), (-2304/5, [1, 1, 2, 2, 3, 3, 5, 5]), (-9216, [1, 1, 2, 2, 5, 11]), (-18432/5, [1, 1, 2, 5, 5, 8]), (-4608/5, [1, 2, 2, 2, 2, 3, 5, 5]), (-18432, [1, 2, 2, 2, 5, 10]), (-18432, [1, 2, 2, 3, 5, 9]), (-18432, [1, 2, 2, 4, 5, 8]), (-117504/5, [1, 2, 2, 5, 5, 7]), (-9216, [1, 2, 2, 5, 6, 6]), (-46080, [1, 2, 2, 17]), (-36864/5, [1, 2, 3, 5, 5, 6]), (-36864/5, [1, 2, 4, 5, 5, 5]), (-73728, [1, 2, 5, 14]), (-36864/5, [1, 5, 5, 11]), (-384/5, [2, 2, 2, 2, 2, 2, 5, 5]), (-9216, [2, 2, 2, 2, 5, 9]), (-18432, [2, 2, 2, 3, 5, 8]), (-18432, [2, 2, 2, 4, 5, 7]), (-108672/5, [2, 2, 2, 5, 5, 6]), (-46080, [2, 2, 2, 16]), (-9216, [2, 2, 3, 3, 5, 7]), (-18432, [2, 2, 3, 4, 5, 6])]

def node92Piece54Output_sector0_chunk1 : RawPoly ℕ := [(-86784/5, [2, 2, 3, 5, 5, 5]), (-46080, [2, 2, 3, 15]), (-67392/5, [2, 2, 4, 4, 5, 5]), (-46080, [2, 2, 4, 14]), (179712, [2, 2, 5, 13]), (-46080, [2, 2, 6, 12]), (-46080, [2, 2, 7, 11]), (-46080, [2, 2, 8, 10]), (-23040, [2, 2, 9, 9]), (-18432/5, [2, 3, 3, 4, 5, 5]), (-73728, [2, 3, 5, 12]), (-73728, [2, 4, 5, 11]), (-152064/5, [2, 5, 5, 10]), (-73728, [2, 5, 6, 9]), (-73728, [2, 5, 7, 8]), (-184320, [2, 20]), (-36864/5, [3, 5, 5, 9]), (-36864/5, [4, 5, 5, 8]), (-36864/5, [5, 5, 5, 7]), (-18432/5, [5, 5, 6, 6]), (-73728, [5, 17])]

def node92Piece54Output_sector0 : RawPoly ℕ := [node92Piece54Output_sector0_chunk0, node92Piece54Output_sector0_chunk1].flatten

def node92Piece54Output : SectorVector := [(0, node92Piece54Output_sector0)]

def node92Piece54UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [2, 2, 5, 5])]

def node92Piece54UnitInput_sector0 : RawPoly ℕ := [node92Piece54UnitInput_sector0_chunk0].flatten

def node92Piece54UnitInput : SectorVector := [(0, node92Piece54UnitInput_sector0)]

def node92Piece54UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 2, 2, 5, 5, 5]), (12, [1, 1, 2, 2, 2, 4, 5, 5]), (6, [1, 1, 2, 2, 3, 3, 5, 5]), (120, [1, 1, 2, 2, 5, 11]), (48, [1, 1, 2, 5, 5, 8]), (12, [1, 2, 2, 2, 2, 3, 5, 5]), (240, [1, 2, 2, 2, 5, 10]), (240, [1, 2, 2, 3, 5, 9]), (240, [1, 2, 2, 4, 5, 8]), (306, [1, 2, 2, 5, 5, 7]), (120, [1, 2, 2, 5, 6, 6]), (600, [1, 2, 2, 17]), (96, [1, 2, 3, 5, 5, 6]), (96, [1, 2, 4, 5, 5, 5]), (960, [1, 2, 5, 14]), (96, [1, 5, 5, 11]), (1, [2, 2, 2, 2, 2, 2, 5, 5]), (120, [2, 2, 2, 2, 5, 9]), (240, [2, 2, 2, 3, 5, 8]), (240, [2, 2, 2, 4, 5, 7]), (283, [2, 2, 2, 5, 5, 6]), (600, [2, 2, 2, 16]), (120, [2, 2, 3, 3, 5, 7]), (240, [2, 2, 3, 4, 5, 6])]

def node92Piece54UnitOutput_sector0_chunk1 : RawPoly ℕ := [(226, [2, 2, 3, 5, 5, 5]), (600, [2, 2, 3, 15]), (351/2, [2, 2, 4, 4, 5, 5]), (600, [2, 2, 4, 14]), (-2340, [2, 2, 5, 13]), (600, [2, 2, 6, 12]), (600, [2, 2, 7, 11]), (600, [2, 2, 8, 10]), (300, [2, 2, 9, 9]), (48, [2, 3, 3, 4, 5, 5]), (960, [2, 3, 5, 12]), (960, [2, 4, 5, 11]), (396, [2, 5, 5, 10]), (960, [2, 5, 6, 9]), (960, [2, 5, 7, 8]), (2400, [2, 20]), (96, [3, 5, 5, 9]), (96, [4, 5, 5, 8]), (96, [5, 5, 5, 7]), (48, [5, 5, 6, 6]), (960, [5, 17])]

def node92Piece54UnitOutput_sector0 : RawPoly ℕ := [node92Piece54UnitOutput_sector0_chunk0, node92Piece54UnitOutput_sector0_chunk1].flatten

def node92Piece54UnitOutput : SectorVector := [(0, node92Piece54UnitOutput_sector0)]

theorem node92Piece54_check : neutralDirectS JR (-5) node92Piece54UnitInput = node92Piece54UnitOutput := by decide +kernel

theorem node92Piece54_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-5)
    (evaluate node92Piece54Input) = evaluate node92Piece54Output :=
  mode_of_scaled _ _ (-384/5) node92Piece54UnitInput node92Piece54UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node92Piece54_check)

def node92Piece55Input_sector0 : RawPoly ℕ := [(160, [2, 3, 3, 6])]

def node92Piece55Input : SectorVector := [(0, node92Piece55Input_sector0)]
def node92Piece55Output_sector0_chunk0 : RawPoly ℕ := [(640, [1, 1, 1, 2, 3, 3, 5, 6]), (1920, [1, 1, 2, 2, 3, 3, 4, 6]), (960, [1, 1, 2, 3, 3, 3, 3, 6]), (11520, [1, 1, 2, 3, 3, 12]), (11520, [1, 1, 2, 3, 6, 9]), (3840, [1, 1, 3, 3, 6, 8]), (1920, [1, 2, 2, 2, 3, 3, 3, 6]), (23040, [1, 2, 2, 3, 3, 11]), (23040, [1, 2, 2, 3, 6, 8]), (23040, [1, 2, 3, 3, 3, 10]), (23040, [1, 2, 3, 3, 4, 9]), (23040, [1, 2, 3, 3, 5, 8]), (48960, [1, 2, 3, 3, 6, 7]), (23040, [1, 2, 3, 4, 6, 6]), (11520, [1, 2, 3, 5, 5, 6]), (138240, [1, 2, 3, 16]), (34560, [1, 2, 6, 13]), (7680, [1, 3, 3, 3, 6, 6]), (7680, [1, 3, 3, 4, 5, 6]), (46080, [1, 3, 3, 15]), (46080, [1, 3, 6, 12]), (160, [2, 2, 2, 2, 2, 3, 3, 6]), (11520, [2, 2, 2, 3, 3, 10]), (11520, [2, 2, 2, 3, 6, 7])]

def node92Piece55Output_sector0_chunk1 : RawPoly ℕ := [(23040, [2, 2, 3, 3, 3, 9]), (23040, [2, 2, 3, 3, 4, 8]), (23040, [2, 2, 3, 3, 5, 7]), (37600, [2, 2, 3, 3, 6, 6]), (23040, [2, 2, 3, 4, 5, 6]), (138240, [2, 2, 3, 15]), (34560, [2, 2, 6, 12]), (11520, [2, 3, 3, 3, 3, 8]), (23040, [2, 3, 3, 3, 4, 7]), (43840, [2, 3, 3, 3, 5, 6]), (28080, [2, 3, 3, 4, 4, 6]), (11520, [2, 3, 3, 4, 5, 5]), (-281280, [2, 3, 3, 14]), (138240, [2, 3, 4, 13]), (138240, [2, 3, 5, 12]), (-1920, [2, 3, 6, 11]), (138240, [2, 3, 7, 10]), (138240, [2, 3, 8, 9]), (34560, [2, 4, 6, 10]), (34560, [2, 5, 6, 9]), (34560, [2, 6, 6, 8]), (17280, [2, 6, 7, 7]), (207360, [2, 20]), (3840, [3, 3, 3, 3, 4, 6])]

def node92Piece55Output_sector0_chunk2 : RawPoly ℕ := [(46080, [3, 3, 3, 13]), (46080, [3, 3, 4, 12]), (46080, [3, 3, 5, 11]), (39360, [3, 3, 6, 10]), (46080, [3, 3, 7, 9]), (23040, [3, 3, 8, 8]), (46080, [3, 4, 6, 9]), (46080, [3, 5, 6, 8]), (46080, [3, 6, 6, 7]), (276480, [3, 19]), (69120, [6, 16])]

def node92Piece55Output_sector0 : RawPoly ℕ := [node92Piece55Output_sector0_chunk0, node92Piece55Output_sector0_chunk1, node92Piece55Output_sector0_chunk2].flatten

def node92Piece55Output : SectorVector := [(0, node92Piece55Output_sector0)]

def node92Piece55UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [2, 3, 3, 6])]

def node92Piece55UnitInput_sector0 : RawPoly ℕ := [node92Piece55UnitInput_sector0_chunk0].flatten

def node92Piece55UnitInput : SectorVector := [(0, node92Piece55UnitInput_sector0)]

def node92Piece55UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 2, 3, 3, 5, 6]), (12, [1, 1, 2, 2, 3, 3, 4, 6]), (6, [1, 1, 2, 3, 3, 3, 3, 6]), (72, [1, 1, 2, 3, 3, 12]), (72, [1, 1, 2, 3, 6, 9]), (24, [1, 1, 3, 3, 6, 8]), (12, [1, 2, 2, 2, 3, 3, 3, 6]), (144, [1, 2, 2, 3, 3, 11]), (144, [1, 2, 2, 3, 6, 8]), (144, [1, 2, 3, 3, 3, 10]), (144, [1, 2, 3, 3, 4, 9]), (144, [1, 2, 3, 3, 5, 8]), (306, [1, 2, 3, 3, 6, 7]), (144, [1, 2, 3, 4, 6, 6]), (72, [1, 2, 3, 5, 5, 6]), (864, [1, 2, 3, 16]), (216, [1, 2, 6, 13]), (48, [1, 3, 3, 3, 6, 6]), (48, [1, 3, 3, 4, 5, 6]), (288, [1, 3, 3, 15]), (288, [1, 3, 6, 12]), (1, [2, 2, 2, 2, 2, 3, 3, 6]), (72, [2, 2, 2, 3, 3, 10]), (72, [2, 2, 2, 3, 6, 7])]

def node92Piece55UnitOutput_sector0_chunk1 : RawPoly ℕ := [(144, [2, 2, 3, 3, 3, 9]), (144, [2, 2, 3, 3, 4, 8]), (144, [2, 2, 3, 3, 5, 7]), (235, [2, 2, 3, 3, 6, 6]), (144, [2, 2, 3, 4, 5, 6]), (864, [2, 2, 3, 15]), (216, [2, 2, 6, 12]), (72, [2, 3, 3, 3, 3, 8]), (144, [2, 3, 3, 3, 4, 7]), (274, [2, 3, 3, 3, 5, 6]), (351/2, [2, 3, 3, 4, 4, 6]), (72, [2, 3, 3, 4, 5, 5]), (-1758, [2, 3, 3, 14]), (864, [2, 3, 4, 13]), (864, [2, 3, 5, 12]), (-12, [2, 3, 6, 11]), (864, [2, 3, 7, 10]), (864, [2, 3, 8, 9]), (216, [2, 4, 6, 10]), (216, [2, 5, 6, 9]), (216, [2, 6, 6, 8]), (108, [2, 6, 7, 7]), (1296, [2, 20]), (24, [3, 3, 3, 3, 4, 6])]

def node92Piece55UnitOutput_sector0_chunk2 : RawPoly ℕ := [(288, [3, 3, 3, 13]), (288, [3, 3, 4, 12]), (288, [3, 3, 5, 11]), (246, [3, 3, 6, 10]), (288, [3, 3, 7, 9]), (144, [3, 3, 8, 8]), (288, [3, 4, 6, 9]), (288, [3, 5, 6, 8]), (288, [3, 6, 6, 7]), (1728, [3, 19]), (432, [6, 16])]

def node92Piece55UnitOutput_sector0 : RawPoly ℕ := [node92Piece55UnitOutput_sector0_chunk0, node92Piece55UnitOutput_sector0_chunk1, node92Piece55UnitOutput_sector0_chunk2].flatten

def node92Piece55UnitOutput : SectorVector := [(0, node92Piece55UnitOutput_sector0)]

theorem node92Piece55_check : neutralDirectS JR (-5) node92Piece55UnitInput = node92Piece55UnitOutput := by decide +kernel

theorem node92Piece55_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-5)
    (evaluate node92Piece55Input) = evaluate node92Piece55Output :=
  mode_of_scaled _ _ (160) node92Piece55UnitInput node92Piece55UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node92Piece55_check)

def node92Piece56Input_sector0 : RawPoly ℕ := [(-16, [2, 3, 4, 5])]

def node92Piece56Input : SectorVector := [(0, node92Piece56Input_sector0)]
def node92Piece56Output_sector0_chunk0 : RawPoly ℕ := [(-64, [1, 1, 1, 2, 3, 4, 5, 5]), (-192, [1, 1, 2, 2, 3, 4, 4, 5]), (-96, [1, 1, 2, 3, 3, 3, 4, 5]), (-960, [1, 1, 2, 3, 4, 11]), (-768, [1, 1, 2, 3, 5, 10]), (-576, [1, 1, 2, 4, 5, 9]), (-384, [1, 1, 3, 4, 5, 8]), (-192, [1, 2, 2, 2, 3, 3, 4, 5]), (-1920, [1, 2, 2, 3, 4, 10]), (-1536, [1, 2, 2, 3, 5, 9]), (-1152, [1, 2, 2, 4, 5, 8]), (-1920, [1, 2, 3, 3, 4, 9]), (-1536, [1, 2, 3, 3, 5, 8]), (-1920, [1, 2, 3, 4, 4, 8]), (-4896, [1, 2, 3, 4, 5, 7]), (-960, [1, 2, 3, 4, 6, 6]), (-1536, [1, 2, 3, 5, 5, 6]), (-7680, [1, 2, 3, 16]), (-1152, [1, 2, 4, 4, 5, 6]), (-576, [1, 2, 4, 5, 5, 5]), (-5760, [1, 2, 4, 15]), (-4608, [1, 2, 5, 14]), (-768, [1, 3, 3, 4, 5, 6]), (-768, [1, 3, 4, 4, 5, 5])]

def node92Piece56Output_sector0_chunk1 : RawPoly ℕ := [(-3840, [1, 3, 4, 14]), (-3072, [1, 3, 5, 13]), (-2304, [1, 4, 5, 12]), (-16, [2, 2, 2, 2, 2, 3, 4, 5]), (-960, [2, 2, 2, 3, 4, 9]), (-768, [2, 2, 2, 3, 5, 8]), (-576, [2, 2, 2, 4, 5, 7]), (-1920, [2, 2, 3, 3, 4, 8]), (-1536, [2, 2, 3, 3, 5, 7]), (-1920, [2, 2, 3, 4, 4, 7]), (-4912, [2, 2, 3, 4, 5, 6]), (-768, [2, 2, 3, 5, 5, 5]), (-7680, [2, 2, 3, 15]), (-1152, [2, 2, 4, 4, 5, 5]), (-5760, [2, 2, 4, 14]), (-4608, [2, 2, 5, 13]), (-960, [2, 3, 3, 3, 4, 7]), (-768, [2, 3, 3, 3, 5, 6]), (-1920, [2, 3, 3, 4, 4, 6]), (-4000, [2, 3, 3, 4, 5, 5]), (-7680, [2, 3, 3, 14]), (-2296, [2, 3, 4, 4, 4, 5]), (13920, [2, 3, 4, 13]), (4160, [2, 3, 5, 12])]

def node92Piece56Output_sector0_chunk2 : RawPoly ℕ := [(-7680, [2, 3, 6, 11]), (-7680, [2, 3, 7, 10]), (-7680, [2, 3, 8, 9]), (-5760, [2, 4, 4, 12]), (-1632, [2, 4, 5, 11]), (-5760, [2, 4, 6, 10]), (-5760, [2, 4, 7, 9]), (-2880, [2, 4, 8, 8]), (-4608, [2, 5, 5, 10]), (-4608, [2, 5, 6, 9]), (-4608, [2, 5, 7, 8]), (-23040, [2, 20]), (-384, [3, 3, 3, 4, 4, 5]), (-3840, [3, 3, 4, 12]), (-3072, [3, 3, 5, 11]), (-3840, [3, 4, 4, 11]), (-3936, [3, 4, 5, 10]), (-3840, [3, 4, 6, 9]), (-3840, [3, 4, 7, 8]), (-3072, [3, 5, 5, 9]), (-3072, [3, 5, 6, 8]), (-1536, [3, 5, 7, 7]), (-15360, [3, 19]), (-2304, [4, 4, 5, 9])]

def node92Piece56Output_sector0_chunk3 : RawPoly ℕ := [(-2304, [4, 5, 5, 8]), (-2304, [4, 5, 6, 7]), (-11520, [4, 18]), (-9216, [5, 17])]

def node92Piece56Output_sector0 : RawPoly ℕ := [node92Piece56Output_sector0_chunk0, node92Piece56Output_sector0_chunk1, node92Piece56Output_sector0_chunk2, node92Piece56Output_sector0_chunk3].flatten

def node92Piece56Output : SectorVector := [(0, node92Piece56Output_sector0)]

def node92Piece56UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [2, 3, 4, 5])]

def node92Piece56UnitInput_sector0 : RawPoly ℕ := [node92Piece56UnitInput_sector0_chunk0].flatten

def node92Piece56UnitInput : SectorVector := [(0, node92Piece56UnitInput_sector0)]

def node92Piece56UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 2, 3, 4, 5, 5]), (12, [1, 1, 2, 2, 3, 4, 4, 5]), (6, [1, 1, 2, 3, 3, 3, 4, 5]), (60, [1, 1, 2, 3, 4, 11]), (48, [1, 1, 2, 3, 5, 10]), (36, [1, 1, 2, 4, 5, 9]), (24, [1, 1, 3, 4, 5, 8]), (12, [1, 2, 2, 2, 3, 3, 4, 5]), (120, [1, 2, 2, 3, 4, 10]), (96, [1, 2, 2, 3, 5, 9]), (72, [1, 2, 2, 4, 5, 8]), (120, [1, 2, 3, 3, 4, 9]), (96, [1, 2, 3, 3, 5, 8]), (120, [1, 2, 3, 4, 4, 8]), (306, [1, 2, 3, 4, 5, 7]), (60, [1, 2, 3, 4, 6, 6]), (96, [1, 2, 3, 5, 5, 6]), (480, [1, 2, 3, 16]), (72, [1, 2, 4, 4, 5, 6]), (36, [1, 2, 4, 5, 5, 5]), (360, [1, 2, 4, 15]), (288, [1, 2, 5, 14]), (48, [1, 3, 3, 4, 5, 6]), (48, [1, 3, 4, 4, 5, 5])]

def node92Piece56UnitOutput_sector0_chunk1 : RawPoly ℕ := [(240, [1, 3, 4, 14]), (192, [1, 3, 5, 13]), (144, [1, 4, 5, 12]), (1, [2, 2, 2, 2, 2, 3, 4, 5]), (60, [2, 2, 2, 3, 4, 9]), (48, [2, 2, 2, 3, 5, 8]), (36, [2, 2, 2, 4, 5, 7]), (120, [2, 2, 3, 3, 4, 8]), (96, [2, 2, 3, 3, 5, 7]), (120, [2, 2, 3, 4, 4, 7]), (307, [2, 2, 3, 4, 5, 6]), (48, [2, 2, 3, 5, 5, 5]), (480, [2, 2, 3, 15]), (72, [2, 2, 4, 4, 5, 5]), (360, [2, 2, 4, 14]), (288, [2, 2, 5, 13]), (60, [2, 3, 3, 3, 4, 7]), (48, [2, 3, 3, 3, 5, 6]), (120, [2, 3, 3, 4, 4, 6]), (250, [2, 3, 3, 4, 5, 5]), (480, [2, 3, 3, 14]), (287/2, [2, 3, 4, 4, 4, 5]), (-870, [2, 3, 4, 13]), (-260, [2, 3, 5, 12])]

def node92Piece56UnitOutput_sector0_chunk2 : RawPoly ℕ := [(480, [2, 3, 6, 11]), (480, [2, 3, 7, 10]), (480, [2, 3, 8, 9]), (360, [2, 4, 4, 12]), (102, [2, 4, 5, 11]), (360, [2, 4, 6, 10]), (360, [2, 4, 7, 9]), (180, [2, 4, 8, 8]), (288, [2, 5, 5, 10]), (288, [2, 5, 6, 9]), (288, [2, 5, 7, 8]), (1440, [2, 20]), (24, [3, 3, 3, 4, 4, 5]), (240, [3, 3, 4, 12]), (192, [3, 3, 5, 11]), (240, [3, 4, 4, 11]), (246, [3, 4, 5, 10]), (240, [3, 4, 6, 9]), (240, [3, 4, 7, 8]), (192, [3, 5, 5, 9]), (192, [3, 5, 6, 8]), (96, [3, 5, 7, 7]), (960, [3, 19]), (144, [4, 4, 5, 9])]

def node92Piece56UnitOutput_sector0_chunk3 : RawPoly ℕ := [(144, [4, 5, 5, 8]), (144, [4, 5, 6, 7]), (720, [4, 18]), (576, [5, 17])]

def node92Piece56UnitOutput_sector0 : RawPoly ℕ := [node92Piece56UnitOutput_sector0_chunk0, node92Piece56UnitOutput_sector0_chunk1, node92Piece56UnitOutput_sector0_chunk2, node92Piece56UnitOutput_sector0_chunk3].flatten

def node92Piece56UnitOutput : SectorVector := [(0, node92Piece56UnitOutput_sector0)]

theorem node92Piece56_check : neutralDirectS JR (-5) node92Piece56UnitInput = node92Piece56UnitOutput := by decide +kernel

theorem node92Piece56_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-5)
    (evaluate node92Piece56Input) = evaluate node92Piece56Output :=
  mode_of_scaled _ _ (-16) node92Piece56UnitInput node92Piece56UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node92Piece56_check)

def node92Piece57Input_sector0 : RawPoly ℕ := [(-80, [2, 4, 4, 4])]

def node92Piece57Input : SectorVector := [(0, node92Piece57Input_sector0)]
def node92Piece57Output_sector0_chunk0 : RawPoly ℕ := [(-320, [1, 1, 1, 2, 4, 4, 4, 5]), (-960, [1, 1, 2, 2, 4, 4, 4, 4]), (-480, [1, 1, 2, 3, 3, 4, 4, 4]), (-11520, [1, 1, 2, 4, 4, 10]), (-1920, [1, 1, 4, 4, 4, 8]), (-960, [1, 2, 2, 2, 3, 4, 4, 4]), (-23040, [1, 2, 2, 4, 4, 9]), (-23040, [1, 2, 3, 4, 4, 8]), (-24480, [1, 2, 4, 4, 4, 7]), (-23040, [1, 2, 4, 4, 5, 6]), (-92160, [1, 2, 4, 15]), (-3840, [1, 3, 4, 4, 4, 6]), (-3840, [1, 4, 4, 4, 4, 5]), (-46080, [1, 4, 4, 13]), (-80, [2, 2, 2, 2, 2, 4, 4, 4]), (-11520, [2, 2, 2, 4, 4, 8]), (-23040, [2, 2, 3, 4, 4, 7]), (-24560, [2, 2, 4, 4, 4, 6]), (-11520, [2, 2, 4, 4, 5, 5]), (-92160, [2, 2, 4, 14]), (-11520, [2, 3, 3, 4, 4, 6]), (-27680, [2, 3, 4, 4, 4, 5]), (-92160, [2, 3, 4, 13]), (-6360, [2, 4, 4, 4, 4, 4])]

def node92Piece57Output_sector0_chunk1 : RawPoly ℕ := [(154560, [2, 4, 4, 12]), (-92160, [2, 4, 5, 11]), (-92160, [2, 4, 6, 10]), (-92160, [2, 4, 7, 9]), (-46080, [2, 4, 8, 8]), (-122880, [2, 20]), (-1920, [3, 3, 4, 4, 4, 4]), (-46080, [3, 4, 4, 11]), (-19680, [4, 4, 4, 10]), (-46080, [4, 4, 5, 9]), (-46080, [4, 4, 6, 8]), (-23040, [4, 4, 7, 7]), (-184320, [4, 18])]

def node92Piece57Output_sector0 : RawPoly ℕ := [node92Piece57Output_sector0_chunk0, node92Piece57Output_sector0_chunk1].flatten

def node92Piece57Output : SectorVector := [(0, node92Piece57Output_sector0)]

def node92Piece57UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [2, 4, 4, 4])]

def node92Piece57UnitInput_sector0 : RawPoly ℕ := [node92Piece57UnitInput_sector0_chunk0].flatten

def node92Piece57UnitInput : SectorVector := [(0, node92Piece57UnitInput_sector0)]

def node92Piece57UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 2, 4, 4, 4, 5]), (12, [1, 1, 2, 2, 4, 4, 4, 4]), (6, [1, 1, 2, 3, 3, 4, 4, 4]), (144, [1, 1, 2, 4, 4, 10]), (24, [1, 1, 4, 4, 4, 8]), (12, [1, 2, 2, 2, 3, 4, 4, 4]), (288, [1, 2, 2, 4, 4, 9]), (288, [1, 2, 3, 4, 4, 8]), (306, [1, 2, 4, 4, 4, 7]), (288, [1, 2, 4, 4, 5, 6]), (1152, [1, 2, 4, 15]), (48, [1, 3, 4, 4, 4, 6]), (48, [1, 4, 4, 4, 4, 5]), (576, [1, 4, 4, 13]), (1, [2, 2, 2, 2, 2, 4, 4, 4]), (144, [2, 2, 2, 4, 4, 8]), (288, [2, 2, 3, 4, 4, 7]), (307, [2, 2, 4, 4, 4, 6]), (144, [2, 2, 4, 4, 5, 5]), (1152, [2, 2, 4, 14]), (144, [2, 3, 3, 4, 4, 6]), (346, [2, 3, 4, 4, 4, 5]), (1152, [2, 3, 4, 13]), (159/2, [2, 4, 4, 4, 4, 4])]

def node92Piece57UnitOutput_sector0_chunk1 : RawPoly ℕ := [(-1932, [2, 4, 4, 12]), (1152, [2, 4, 5, 11]), (1152, [2, 4, 6, 10]), (1152, [2, 4, 7, 9]), (576, [2, 4, 8, 8]), (1536, [2, 20]), (24, [3, 3, 4, 4, 4, 4]), (576, [3, 4, 4, 11]), (246, [4, 4, 4, 10]), (576, [4, 4, 5, 9]), (576, [4, 4, 6, 8]), (288, [4, 4, 7, 7]), (2304, [4, 18])]

def node92Piece57UnitOutput_sector0 : RawPoly ℕ := [node92Piece57UnitOutput_sector0_chunk0, node92Piece57UnitOutput_sector0_chunk1].flatten

def node92Piece57UnitOutput : SectorVector := [(0, node92Piece57UnitOutput_sector0)]

theorem node92Piece57_check : neutralDirectS JR (-5) node92Piece57UnitInput = node92Piece57UnitOutput := by decide +kernel

theorem node92Piece57_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-5)
    (evaluate node92Piece57Input) = evaluate node92Piece57Output :=
  mode_of_scaled _ _ (-80) node92Piece57UnitInput node92Piece57UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node92Piece57_check)

def node92Piece58Input_sector0 : RawPoly ℕ := [(-80, [2, 12])]

def node92Piece58Input : SectorVector := [(0, node92Piece58Input_sector0)]
def node92Piece58Output_sector0_chunk0 : RawPoly ℕ := [(-320, [1, 1, 1, 2, 5, 12]), (-960, [1, 1, 2, 2, 4, 12]), (-480, [1, 1, 2, 3, 3, 12]), (-11520, [1, 1, 2, 18]), (-1920, [1, 1, 8, 12]), (-960, [1, 2, 2, 2, 3, 12]), (-23040, [1, 2, 2, 17]), (-23040, [1, 2, 3, 16]), (-23040, [1, 2, 4, 15]), (-23040, [1, 2, 5, 14]), (-23040, [1, 2, 6, 13]), (-24480, [1, 2, 7, 12]), (-23040, [1, 2, 8, 11]), (-23040, [1, 2, 9, 10]), (-3840, [1, 3, 6, 12]), (-3840, [1, 4, 5, 12]), (-46080, [1, 21]), (-80, [2, 2, 2, 2, 2, 12]), (-11520, [2, 2, 2, 16]), (-23040, [2, 2, 3, 15]), (-23040, [2, 2, 4, 14]), (-23040, [2, 2, 5, 13]), (-24560, [2, 2, 6, 12]), (-23040, [2, 2, 7, 11])]

def node92Piece58Output_sector0_chunk1 : RawPoly ℕ := [(-23040, [2, 2, 8, 10]), (-11520, [2, 2, 9, 9]), (-11520, [2, 3, 3, 14]), (-23040, [2, 3, 4, 13]), (-27680, [2, 3, 5, 12]), (-23040, [2, 3, 6, 11]), (-23040, [2, 3, 7, 10]), (-23040, [2, 3, 8, 9]), (-14040, [2, 4, 4, 12]), (-23040, [2, 4, 5, 11]), (-23040, [2, 4, 6, 10]), (-23040, [2, 4, 7, 9]), (-11520, [2, 4, 8, 8]), (-11520, [2, 5, 5, 10]), (-23040, [2, 5, 6, 9]), (-23040, [2, 5, 7, 8]), (-11520, [2, 6, 6, 8]), (-11520, [2, 6, 7, 7]), (1168320, [2, 20]), (-1920, [3, 3, 4, 12]), (-46080, [3, 19]), (-46080, [4, 18]), (-46080, [5, 17]), (-46080, [6, 16])]

def node92Piece58Output_sector0_chunk2 : RawPoly ℕ := [(-46080, [7, 15]), (-46080, [8, 14]), (-46080, [9, 13]), (-19680, [10, 12]), (-23040, [11, 11])]

def node92Piece58Output_sector0 : RawPoly ℕ := [node92Piece58Output_sector0_chunk0, node92Piece58Output_sector0_chunk1, node92Piece58Output_sector0_chunk2].flatten

def node92Piece58Output : SectorVector := [(0, node92Piece58Output_sector0)]

def node92Piece58UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [2, 12])]

def node92Piece58UnitInput_sector0 : RawPoly ℕ := [node92Piece58UnitInput_sector0_chunk0].flatten

def node92Piece58UnitInput : SectorVector := [(0, node92Piece58UnitInput_sector0)]

def node92Piece58UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 2, 5, 12]), (12, [1, 1, 2, 2, 4, 12]), (6, [1, 1, 2, 3, 3, 12]), (144, [1, 1, 2, 18]), (24, [1, 1, 8, 12]), (12, [1, 2, 2, 2, 3, 12]), (288, [1, 2, 2, 17]), (288, [1, 2, 3, 16]), (288, [1, 2, 4, 15]), (288, [1, 2, 5, 14]), (288, [1, 2, 6, 13]), (306, [1, 2, 7, 12]), (288, [1, 2, 8, 11]), (288, [1, 2, 9, 10]), (48, [1, 3, 6, 12]), (48, [1, 4, 5, 12]), (576, [1, 21]), (1, [2, 2, 2, 2, 2, 12]), (144, [2, 2, 2, 16]), (288, [2, 2, 3, 15]), (288, [2, 2, 4, 14]), (288, [2, 2, 5, 13]), (307, [2, 2, 6, 12]), (288, [2, 2, 7, 11])]

def node92Piece58UnitOutput_sector0_chunk1 : RawPoly ℕ := [(288, [2, 2, 8, 10]), (144, [2, 2, 9, 9]), (144, [2, 3, 3, 14]), (288, [2, 3, 4, 13]), (346, [2, 3, 5, 12]), (288, [2, 3, 6, 11]), (288, [2, 3, 7, 10]), (288, [2, 3, 8, 9]), (351/2, [2, 4, 4, 12]), (288, [2, 4, 5, 11]), (288, [2, 4, 6, 10]), (288, [2, 4, 7, 9]), (144, [2, 4, 8, 8]), (144, [2, 5, 5, 10]), (288, [2, 5, 6, 9]), (288, [2, 5, 7, 8]), (144, [2, 6, 6, 8]), (144, [2, 6, 7, 7]), (-14604, [2, 20]), (24, [3, 3, 4, 12]), (576, [3, 19]), (576, [4, 18]), (576, [5, 17]), (576, [6, 16])]

def node92Piece58UnitOutput_sector0_chunk2 : RawPoly ℕ := [(576, [7, 15]), (576, [8, 14]), (576, [9, 13]), (246, [10, 12]), (288, [11, 11])]

def node92Piece58UnitOutput_sector0 : RawPoly ℕ := [node92Piece58UnitOutput_sector0_chunk0, node92Piece58UnitOutput_sector0_chunk1, node92Piece58UnitOutput_sector0_chunk2].flatten

def node92Piece58UnitOutput : SectorVector := [(0, node92Piece58UnitOutput_sector0)]

theorem node92Piece58_check : neutralDirectS JR (-5) node92Piece58UnitInput = node92Piece58UnitOutput := by decide +kernel

theorem node92Piece58_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-5)
    (evaluate node92Piece58Input) = evaluate node92Piece58Output :=
  mode_of_scaled _ _ (-80) node92Piece58UnitInput node92Piece58UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node92Piece58_check)

def node92Piece59Input_sector0 : RawPoly ℕ := [(2432/27, [3, 3, 3, 5])]

def node92Piece59Input : SectorVector := [(0, node92Piece59Input_sector0)]
def node92Piece59Output_sector0_chunk0 : RawPoly ℕ := [(9728/27, [1, 1, 1, 3, 3, 3, 5, 5]), (9728/9, [1, 1, 2, 3, 3, 3, 4, 5]), (4864/9, [1, 1, 3, 3, 3, 3, 3, 5]), (48640/9, [1, 1, 3, 3, 3, 11]), (9728, [1, 1, 3, 3, 5, 9]), (9728/9, [1, 2, 2, 3, 3, 3, 3, 5]), (97280/9, [1, 2, 3, 3, 3, 10]), (19456, [1, 2, 3, 3, 5, 8]), (97280/9, [1, 3, 3, 3, 3, 9]), (97280/9, [1, 3, 3, 3, 4, 8]), (82688/3, [1, 3, 3, 3, 5, 7]), (48640/9, [1, 3, 3, 3, 6, 6]), (19456, [1, 3, 3, 4, 5, 6]), (9728, [1, 3, 3, 5, 5, 5]), (97280, [1, 3, 3, 15]), (58368, [1, 3, 5, 13]), (2432/27, [2, 2, 2, 2, 3, 3, 3, 5]), (48640/9, [2, 2, 3, 3, 3, 9]), (9728, [2, 2, 3, 3, 5, 7]), (97280/9, [2, 3, 3, 3, 3, 8]), (97280/9, [2, 3, 3, 3, 4, 7]), (804992/27, [2, 3, 3, 3, 5, 6]), (19456, [2, 3, 3, 4, 5, 5]), (97280, [2, 3, 3, 14])]

def node92Piece59Output_sector0_chunk1 : RawPoly ℕ := [(58368, [2, 3, 5, 12]), (48640/9, [3, 3, 3, 3, 3, 7]), (97280/9, [3, 3, 3, 3, 4, 6]), (432896/27, [3, 3, 3, 3, 5, 5]), (15808, [3, 3, 3, 4, 4, 5]), (-705280/9, [3, 3, 3, 13]), (97280, [3, 3, 4, 12]), (-92416/3, [3, 3, 5, 11]), (97280, [3, 3, 6, 10]), (97280, [3, 3, 7, 9]), (48640, [3, 3, 8, 8]), (58368, [3, 4, 5, 10]), (58368, [3, 5, 5, 9]), (58368, [3, 5, 6, 8]), (29184, [3, 5, 7, 7]), (291840, [3, 19]), (58368, [5, 17])]

def node92Piece59Output_sector0 : RawPoly ℕ := [node92Piece59Output_sector0_chunk0, node92Piece59Output_sector0_chunk1].flatten

def node92Piece59Output : SectorVector := [(0, node92Piece59Output_sector0)]

def node92Piece59UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [3, 3, 3, 5])]

def node92Piece59UnitInput_sector0 : RawPoly ℕ := [node92Piece59UnitInput_sector0_chunk0].flatten

def node92Piece59UnitInput : SectorVector := [(0, node92Piece59UnitInput_sector0)]

def node92Piece59UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 3, 3, 3, 5, 5]), (12, [1, 1, 2, 3, 3, 3, 4, 5]), (6, [1, 1, 3, 3, 3, 3, 3, 5]), (60, [1, 1, 3, 3, 3, 11]), (108, [1, 1, 3, 3, 5, 9]), (12, [1, 2, 2, 3, 3, 3, 3, 5]), (120, [1, 2, 3, 3, 3, 10]), (216, [1, 2, 3, 3, 5, 8]), (120, [1, 3, 3, 3, 3, 9]), (120, [1, 3, 3, 3, 4, 8]), (306, [1, 3, 3, 3, 5, 7]), (60, [1, 3, 3, 3, 6, 6]), (216, [1, 3, 3, 4, 5, 6]), (108, [1, 3, 3, 5, 5, 5]), (1080, [1, 3, 3, 15]), (648, [1, 3, 5, 13]), (1, [2, 2, 2, 2, 3, 3, 3, 5]), (60, [2, 2, 3, 3, 3, 9]), (108, [2, 2, 3, 3, 5, 7]), (120, [2, 3, 3, 3, 3, 8]), (120, [2, 3, 3, 3, 4, 7]), (331, [2, 3, 3, 3, 5, 6]), (216, [2, 3, 3, 4, 5, 5]), (1080, [2, 3, 3, 14])]

def node92Piece59UnitOutput_sector0_chunk1 : RawPoly ℕ := [(648, [2, 3, 5, 12]), (60, [3, 3, 3, 3, 3, 7]), (120, [3, 3, 3, 3, 4, 6]), (178, [3, 3, 3, 3, 5, 5]), (351/2, [3, 3, 3, 4, 4, 5]), (-870, [3, 3, 3, 13]), (1080, [3, 3, 4, 12]), (-342, [3, 3, 5, 11]), (1080, [3, 3, 6, 10]), (1080, [3, 3, 7, 9]), (540, [3, 3, 8, 8]), (648, [3, 4, 5, 10]), (648, [3, 5, 5, 9]), (648, [3, 5, 6, 8]), (324, [3, 5, 7, 7]), (3240, [3, 19]), (648, [5, 17])]

def node92Piece59UnitOutput_sector0 : RawPoly ℕ := [node92Piece59UnitOutput_sector0_chunk0, node92Piece59UnitOutput_sector0_chunk1].flatten

def node92Piece59UnitOutput : SectorVector := [(0, node92Piece59UnitOutput_sector0)]

theorem node92Piece59_check : neutralDirectS JR (-5) node92Piece59UnitInput = node92Piece59UnitOutput := by decide +kernel

theorem node92Piece59_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-5)
    (evaluate node92Piece59Input) = evaluate node92Piece59Output :=
  mode_of_scaled _ _ (2432/27) node92Piece59UnitInput node92Piece59UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node92Piece59_check)

def node92Piece60Input_sector0 : RawPoly ℕ := [(80/3, [3, 3, 4, 4])]

def node92Piece60Input : SectorVector := [(0, node92Piece60Input_sector0)]
def node92Piece60Output_sector0_chunk0 : RawPoly ℕ := [(320/3, [1, 1, 1, 3, 3, 4, 4, 5]), (320, [1, 1, 2, 3, 3, 4, 4, 4]), (160, [1, 1, 3, 3, 3, 3, 4, 4]), (2560, [1, 1, 3, 3, 4, 10]), (1920, [1, 1, 3, 4, 4, 9]), (320, [1, 2, 2, 3, 3, 3, 4, 4]), (5120, [1, 2, 3, 3, 4, 9]), (3840, [1, 2, 3, 4, 4, 8]), (5120, [1, 3, 3, 3, 4, 8]), (8160, [1, 3, 3, 4, 4, 7]), (5120, [1, 3, 3, 4, 5, 6]), (10240, [1, 3, 3, 15]), (3840, [1, 3, 4, 4, 4, 6]), (1920, [1, 3, 4, 4, 5, 5]), (30720, [1, 3, 4, 14]), (5760, [1, 4, 4, 13]), (80/3, [2, 2, 2, 2, 3, 3, 4, 4]), (2560, [2, 2, 3, 3, 4, 8]), (1920, [2, 2, 3, 4, 4, 7]), (5120, [2, 3, 3, 3, 4, 7]), (26480/3, [2, 3, 3, 4, 4, 6]), (2560, [2, 3, 3, 4, 5, 5]), (10240, [2, 3, 3, 14]), (3840, [2, 3, 4, 4, 4, 5])]

def node92Piece60Output_sector0_chunk1 : RawPoly ℕ := [(30720, [2, 3, 4, 13]), (5760, [2, 4, 4, 12]), (2560, [3, 3, 3, 3, 4, 6]), (21920/3, [3, 3, 3, 4, 4, 5]), (10240, [3, 3, 3, 13]), (8920/3, [3, 3, 4, 4, 4, 4]), (-72320/3, [3, 3, 4, 12]), (10240, [3, 3, 5, 11]), (10240, [3, 3, 6, 10]), (10240, [3, 3, 7, 9]), (5120, [3, 3, 8, 8]), (-320, [3, 4, 4, 11]), (30720, [3, 4, 5, 10]), (30720, [3, 4, 6, 9]), (30720, [3, 4, 7, 8]), (61440, [3, 19]), (5760, [4, 4, 4, 10]), (5760, [4, 4, 5, 9]), (5760, [4, 4, 6, 8]), (2880, [4, 4, 7, 7]), (46080, [4, 18])]

def node92Piece60Output_sector0 : RawPoly ℕ := [node92Piece60Output_sector0_chunk0, node92Piece60Output_sector0_chunk1].flatten

def node92Piece60Output : SectorVector := [(0, node92Piece60Output_sector0)]

def node92Piece60UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [3, 3, 4, 4])]

def node92Piece60UnitInput_sector0 : RawPoly ℕ := [node92Piece60UnitInput_sector0_chunk0].flatten

def node92Piece60UnitInput : SectorVector := [(0, node92Piece60UnitInput_sector0)]

def node92Piece60UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 3, 3, 4, 4, 5]), (12, [1, 1, 2, 3, 3, 4, 4, 4]), (6, [1, 1, 3, 3, 3, 3, 4, 4]), (96, [1, 1, 3, 3, 4, 10]), (72, [1, 1, 3, 4, 4, 9]), (12, [1, 2, 2, 3, 3, 3, 4, 4]), (192, [1, 2, 3, 3, 4, 9]), (144, [1, 2, 3, 4, 4, 8]), (192, [1, 3, 3, 3, 4, 8]), (306, [1, 3, 3, 4, 4, 7]), (192, [1, 3, 3, 4, 5, 6]), (384, [1, 3, 3, 15]), (144, [1, 3, 4, 4, 4, 6]), (72, [1, 3, 4, 4, 5, 5]), (1152, [1, 3, 4, 14]), (216, [1, 4, 4, 13]), (1, [2, 2, 2, 2, 3, 3, 4, 4]), (96, [2, 2, 3, 3, 4, 8]), (72, [2, 2, 3, 4, 4, 7]), (192, [2, 3, 3, 3, 4, 7]), (331, [2, 3, 3, 4, 4, 6]), (96, [2, 3, 3, 4, 5, 5]), (384, [2, 3, 3, 14]), (144, [2, 3, 4, 4, 4, 5])]

def node92Piece60UnitOutput_sector0_chunk1 : RawPoly ℕ := [(1152, [2, 3, 4, 13]), (216, [2, 4, 4, 12]), (96, [3, 3, 3, 3, 4, 6]), (274, [3, 3, 3, 4, 4, 5]), (384, [3, 3, 3, 13]), (223/2, [3, 3, 4, 4, 4, 4]), (-904, [3, 3, 4, 12]), (384, [3, 3, 5, 11]), (384, [3, 3, 6, 10]), (384, [3, 3, 7, 9]), (192, [3, 3, 8, 8]), (-12, [3, 4, 4, 11]), (1152, [3, 4, 5, 10]), (1152, [3, 4, 6, 9]), (1152, [3, 4, 7, 8]), (2304, [3, 19]), (216, [4, 4, 4, 10]), (216, [4, 4, 5, 9]), (216, [4, 4, 6, 8]), (108, [4, 4, 7, 7]), (1728, [4, 18])]

def node92Piece60UnitOutput_sector0 : RawPoly ℕ := [node92Piece60UnitOutput_sector0_chunk0, node92Piece60UnitOutput_sector0_chunk1].flatten

def node92Piece60UnitOutput : SectorVector := [(0, node92Piece60UnitOutput_sector0)]

theorem node92Piece60_check : neutralDirectS JR (-5) node92Piece60UnitInput = node92Piece60UnitOutput := by decide +kernel

theorem node92Piece60_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-5)
    (evaluate node92Piece60Input) = evaluate node92Piece60Output :=
  mode_of_scaled _ _ (80/3) node92Piece60UnitInput node92Piece60UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node92Piece60_check)

def node92Piece61Input_sector0 : RawPoly ℕ := [(960/11, [3, 11])]

def node92Piece61Input : SectorVector := [(0, node92Piece61Input_sector0)]
def node92Piece61Output_sector0_chunk0 : RawPoly ℕ := [(3840/11, [1, 1, 1, 3, 5, 11]), (11520/11, [1, 1, 2, 3, 4, 11]), (5760/11, [1, 1, 3, 3, 3, 11]), (11520, [1, 1, 3, 17]), (34560/11, [1, 1, 9, 11]), (11520/11, [1, 2, 2, 3, 3, 11]), (23040, [1, 2, 3, 16]), (69120/11, [1, 2, 8, 11]), (23040, [1, 3, 3, 15]), (23040, [1, 3, 4, 14]), (23040, [1, 3, 5, 13]), (23040, [1, 3, 6, 12]), (293760/11, [1, 3, 7, 11]), (23040, [1, 3, 8, 10]), (11520, [1, 3, 9, 9]), (69120/11, [1, 4, 6, 11]), (34560/11, [1, 5, 5, 11]), (69120, [1, 21]), (960/11, [2, 2, 2, 2, 3, 11]), (11520, [2, 2, 3, 15]), (34560/11, [2, 2, 7, 11]), (23040, [2, 3, 3, 14]), (23040, [2, 3, 4, 13]), (23040, [2, 3, 5, 12])]

def node92Piece61Output_sector0_chunk1 : RawPoly ℕ := [(317760/11, [2, 3, 6, 11]), (23040, [2, 3, 7, 10]), (23040, [2, 3, 8, 9]), (69120/11, [2, 4, 5, 11]), (69120, [2, 20]), (11520, [3, 3, 3, 13]), (23040, [3, 3, 4, 12]), (297600/11, [3, 3, 5, 11]), (23040, [3, 3, 6, 10]), (23040, [3, 3, 7, 9]), (11520, [3, 3, 8, 8]), (168480/11, [3, 4, 4, 11]), (23040, [3, 4, 5, 10]), (23040, [3, 4, 6, 9]), (23040, [3, 4, 7, 8]), (11520, [3, 5, 5, 9]), (23040, [3, 5, 6, 8]), (11520, [3, 5, 7, 7]), (11520, [3, 6, 6, 7]), (-996480, [3, 19]), (69120, [4, 18]), (69120, [5, 17]), (69120, [6, 16]), (69120, [7, 15])]

def node92Piece61Output_sector0_chunk2 : RawPoly ℕ := [(69120, [8, 14]), (69120, [9, 13]), (69120, [10, 12]), (-282240/11, [11, 11])]

def node92Piece61Output_sector0 : RawPoly ℕ := [node92Piece61Output_sector0_chunk0, node92Piece61Output_sector0_chunk1, node92Piece61Output_sector0_chunk2].flatten

def node92Piece61Output : SectorVector := [(0, node92Piece61Output_sector0)]

def node92Piece61UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [3, 11])]

def node92Piece61UnitInput_sector0 : RawPoly ℕ := [node92Piece61UnitInput_sector0_chunk0].flatten

def node92Piece61UnitInput : SectorVector := [(0, node92Piece61UnitInput_sector0)]

def node92Piece61UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 3, 5, 11]), (12, [1, 1, 2, 3, 4, 11]), (6, [1, 1, 3, 3, 3, 11]), (132, [1, 1, 3, 17]), (36, [1, 1, 9, 11]), (12, [1, 2, 2, 3, 3, 11]), (264, [1, 2, 3, 16]), (72, [1, 2, 8, 11]), (264, [1, 3, 3, 15]), (264, [1, 3, 4, 14]), (264, [1, 3, 5, 13]), (264, [1, 3, 6, 12]), (306, [1, 3, 7, 11]), (264, [1, 3, 8, 10]), (132, [1, 3, 9, 9]), (72, [1, 4, 6, 11]), (36, [1, 5, 5, 11]), (792, [1, 21]), (1, [2, 2, 2, 2, 3, 11]), (132, [2, 2, 3, 15]), (36, [2, 2, 7, 11]), (264, [2, 3, 3, 14]), (264, [2, 3, 4, 13]), (264, [2, 3, 5, 12])]

def node92Piece61UnitOutput_sector0_chunk1 : RawPoly ℕ := [(331, [2, 3, 6, 11]), (264, [2, 3, 7, 10]), (264, [2, 3, 8, 9]), (72, [2, 4, 5, 11]), (792, [2, 20]), (132, [3, 3, 3, 13]), (264, [3, 3, 4, 12]), (310, [3, 3, 5, 11]), (264, [3, 3, 6, 10]), (264, [3, 3, 7, 9]), (132, [3, 3, 8, 8]), (351/2, [3, 4, 4, 11]), (264, [3, 4, 5, 10]), (264, [3, 4, 6, 9]), (264, [3, 4, 7, 8]), (132, [3, 5, 5, 9]), (264, [3, 5, 6, 8]), (132, [3, 5, 7, 7]), (132, [3, 6, 6, 7]), (-11418, [3, 19]), (792, [4, 18]), (792, [5, 17]), (792, [6, 16]), (792, [7, 15])]

def node92Piece61UnitOutput_sector0_chunk2 : RawPoly ℕ := [(792, [8, 14]), (792, [9, 13]), (792, [10, 12]), (-294, [11, 11])]

def node92Piece61UnitOutput_sector0 : RawPoly ℕ := [node92Piece61UnitOutput_sector0_chunk0, node92Piece61UnitOutput_sector0_chunk1, node92Piece61UnitOutput_sector0_chunk2].flatten

def node92Piece61UnitOutput : SectorVector := [(0, node92Piece61UnitOutput_sector0)]

theorem node92Piece61_check : neutralDirectS JR (-5) node92Piece61UnitInput = node92Piece61UnitOutput := by decide +kernel

theorem node92Piece61_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-5)
    (evaluate node92Piece61Input) = evaluate node92Piece61Output :=
  mode_of_scaled _ _ (960/11) node92Piece61UnitInput node92Piece61UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node92Piece61_check)

def node92Piece62Input_sector0 : RawPoly ℕ := [(-48, [4, 10])]

def node92Piece62Input : SectorVector := [(0, node92Piece62Input_sector0)]
def node92Piece62Output_sector0_chunk0 : RawPoly ℕ := [(-192, [1, 1, 1, 4, 5, 10]), (-576, [1, 1, 2, 4, 4, 10]), (-288, [1, 1, 3, 3, 4, 10]), (-5760, [1, 1, 4, 16]), (-2304, [1, 1, 10, 10]), (-576, [1, 2, 2, 3, 4, 10]), (-11520, [1, 2, 4, 15]), (-4608, [1, 2, 9, 10]), (-11520, [1, 3, 4, 14]), (-4608, [1, 3, 8, 10]), (-11520, [1, 4, 4, 13]), (-11520, [1, 4, 5, 12]), (-11520, [1, 4, 6, 11]), (-14688, [1, 4, 7, 10]), (-11520, [1, 4, 8, 9]), (-4608, [1, 5, 6, 10]), (-46080, [1, 21]), (-48, [2, 2, 2, 2, 4, 10]), (-5760, [2, 2, 4, 14]), (-2304, [2, 2, 8, 10]), (-11520, [2, 3, 4, 13]), (-4608, [2, 3, 7, 10]), (-11520, [2, 4, 4, 12]), (-11520, [2, 4, 5, 11])]

def node92Piece62Output_sector0_chunk1 : RawPoly ℕ := [(-15888, [2, 4, 6, 10]), (-11520, [2, 4, 7, 9]), (-5760, [2, 4, 8, 8]), (-2304, [2, 5, 5, 10]), (-46080, [2, 20]), (-5760, [3, 3, 4, 12]), (-2304, [3, 3, 6, 10]), (-11520, [3, 4, 4, 11]), (-16608, [3, 4, 5, 10]), (-11520, [3, 4, 6, 9]), (-11520, [3, 4, 7, 8]), (-46080, [3, 19]), (-6888, [4, 4, 4, 10]), (-11520, [4, 4, 5, 9]), (-11520, [4, 4, 6, 8]), (-5760, [4, 4, 7, 7]), (-5760, [4, 5, 5, 8]), (-11520, [4, 5, 6, 7]), (-1920, [4, 6, 6, 6]), (417120, [4, 18]), (-46080, [5, 17]), (-46080, [6, 16]), (-46080, [7, 15]), (-46080, [8, 14])]

def node92Piece62Output_sector0_chunk2 : RawPoly ℕ := [(-46080, [9, 13]), (12480, [10, 12]), (-23040, [11, 11])]

def node92Piece62Output_sector0 : RawPoly ℕ := [node92Piece62Output_sector0_chunk0, node92Piece62Output_sector0_chunk1, node92Piece62Output_sector0_chunk2].flatten

def node92Piece62Output : SectorVector := [(0, node92Piece62Output_sector0)]

def node92Piece62UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [4, 10])]

def node92Piece62UnitInput_sector0 : RawPoly ℕ := [node92Piece62UnitInput_sector0_chunk0].flatten

def node92Piece62UnitInput : SectorVector := [(0, node92Piece62UnitInput_sector0)]

def node92Piece62UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 4, 5, 10]), (12, [1, 1, 2, 4, 4, 10]), (6, [1, 1, 3, 3, 4, 10]), (120, [1, 1, 4, 16]), (48, [1, 1, 10, 10]), (12, [1, 2, 2, 3, 4, 10]), (240, [1, 2, 4, 15]), (96, [1, 2, 9, 10]), (240, [1, 3, 4, 14]), (96, [1, 3, 8, 10]), (240, [1, 4, 4, 13]), (240, [1, 4, 5, 12]), (240, [1, 4, 6, 11]), (306, [1, 4, 7, 10]), (240, [1, 4, 8, 9]), (96, [1, 5, 6, 10]), (960, [1, 21]), (1, [2, 2, 2, 2, 4, 10]), (120, [2, 2, 4, 14]), (48, [2, 2, 8, 10]), (240, [2, 3, 4, 13]), (96, [2, 3, 7, 10]), (240, [2, 4, 4, 12]), (240, [2, 4, 5, 11])]

def node92Piece62UnitOutput_sector0_chunk1 : RawPoly ℕ := [(331, [2, 4, 6, 10]), (240, [2, 4, 7, 9]), (120, [2, 4, 8, 8]), (48, [2, 5, 5, 10]), (960, [2, 20]), (120, [3, 3, 4, 12]), (48, [3, 3, 6, 10]), (240, [3, 4, 4, 11]), (346, [3, 4, 5, 10]), (240, [3, 4, 6, 9]), (240, [3, 4, 7, 8]), (960, [3, 19]), (287/2, [4, 4, 4, 10]), (240, [4, 4, 5, 9]), (240, [4, 4, 6, 8]), (120, [4, 4, 7, 7]), (120, [4, 5, 5, 8]), (240, [4, 5, 6, 7]), (40, [4, 6, 6, 6]), (-8690, [4, 18]), (960, [5, 17]), (960, [6, 16]), (960, [7, 15]), (960, [8, 14])]

def node92Piece62UnitOutput_sector0_chunk2 : RawPoly ℕ := [(960, [9, 13]), (-260, [10, 12]), (480, [11, 11])]

def node92Piece62UnitOutput_sector0 : RawPoly ℕ := [node92Piece62UnitOutput_sector0_chunk0, node92Piece62UnitOutput_sector0_chunk1, node92Piece62UnitOutput_sector0_chunk2].flatten

def node92Piece62UnitOutput : SectorVector := [(0, node92Piece62UnitOutput_sector0)]

theorem node92Piece62_check : neutralDirectS JR (-5) node92Piece62UnitInput = node92Piece62UnitOutput := by decide +kernel

theorem node92Piece62_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-5)
    (evaluate node92Piece62Input) = evaluate node92Piece62Output :=
  mode_of_scaled _ _ (-48) node92Piece62UnitInput node92Piece62UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node92Piece62_check)

def node92Piece63Input_sector0 : RawPoly ℕ := [(32/3, [5, 9])]

def node92Piece63Input : SectorVector := [(0, node92Piece63Input_sector0)]
def node92Piece63Output_sector0_chunk0 : RawPoly ℕ := [(128/3, [1, 1, 1, 5, 5, 9]), (128, [1, 1, 2, 4, 5, 9]), (64, [1, 1, 3, 3, 5, 9]), (1152, [1, 1, 5, 15]), (640, [1, 1, 9, 11]), (128, [1, 2, 2, 3, 5, 9]), (2304, [1, 2, 5, 14]), (1280, [1, 2, 9, 10]), (2304, [1, 3, 5, 13]), (1280, [1, 3, 9, 9]), (2304, [1, 4, 5, 12]), (1280, [1, 4, 8, 9]), (2304, [1, 5, 5, 11]), (2304, [1, 5, 6, 10]), (3264, [1, 5, 7, 9]), (1152, [1, 5, 8, 8]), (640, [1, 6, 6, 9]), (11520, [1, 21]), (32/3, [2, 2, 2, 2, 5, 9]), (1152, [2, 2, 5, 13]), (640, [2, 2, 9, 9]), (2304, [2, 3, 5, 12]), (1280, [2, 3, 8, 9]), (2304, [2, 4, 5, 11])]

def node92Piece63Output_sector0_chunk1 : RawPoly ℕ := [(1280, [2, 4, 7, 9]), (2304, [2, 5, 5, 10]), (10592/3, [2, 5, 6, 9]), (2304, [2, 5, 7, 8]), (11520, [2, 20]), (1152, [3, 3, 5, 11]), (640, [3, 3, 7, 9]), (2304, [3, 4, 5, 10]), (1280, [3, 4, 6, 9]), (9152/3, [3, 5, 5, 9]), (2304, [3, 5, 6, 8]), (1152, [3, 5, 7, 7]), (11520, [3, 19]), (1872, [4, 4, 5, 9]), (2304, [4, 5, 5, 8]), (2304, [4, 5, 6, 7]), (11520, [4, 18]), (1152, [5, 5, 5, 7]), (1152, [5, 5, 6, 6]), (-68160, [5, 17]), (11520, [6, 16]), (11520, [7, 15]), (11520, [8, 14]), (-9280, [9, 13])]

def node92Piece63Output_sector0_chunk2 : RawPoly ℕ := [(11520, [10, 12]), (5760, [11, 11])]

def node92Piece63Output_sector0 : RawPoly ℕ := [node92Piece63Output_sector0_chunk0, node92Piece63Output_sector0_chunk1, node92Piece63Output_sector0_chunk2].flatten

def node92Piece63Output : SectorVector := [(0, node92Piece63Output_sector0)]

def node92Piece63UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [5, 9])]

def node92Piece63UnitInput_sector0 : RawPoly ℕ := [node92Piece63UnitInput_sector0_chunk0].flatten

def node92Piece63UnitInput : SectorVector := [(0, node92Piece63UnitInput_sector0)]

def node92Piece63UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 5, 5, 9]), (12, [1, 1, 2, 4, 5, 9]), (6, [1, 1, 3, 3, 5, 9]), (108, [1, 1, 5, 15]), (60, [1, 1, 9, 11]), (12, [1, 2, 2, 3, 5, 9]), (216, [1, 2, 5, 14]), (120, [1, 2, 9, 10]), (216, [1, 3, 5, 13]), (120, [1, 3, 9, 9]), (216, [1, 4, 5, 12]), (120, [1, 4, 8, 9]), (216, [1, 5, 5, 11]), (216, [1, 5, 6, 10]), (306, [1, 5, 7, 9]), (108, [1, 5, 8, 8]), (60, [1, 6, 6, 9]), (1080, [1, 21]), (1, [2, 2, 2, 2, 5, 9]), (108, [2, 2, 5, 13]), (60, [2, 2, 9, 9]), (216, [2, 3, 5, 12]), (120, [2, 3, 8, 9]), (216, [2, 4, 5, 11])]

def node92Piece63UnitOutput_sector0_chunk1 : RawPoly ℕ := [(120, [2, 4, 7, 9]), (216, [2, 5, 5, 10]), (331, [2, 5, 6, 9]), (216, [2, 5, 7, 8]), (1080, [2, 20]), (108, [3, 3, 5, 11]), (60, [3, 3, 7, 9]), (216, [3, 4, 5, 10]), (120, [3, 4, 6, 9]), (286, [3, 5, 5, 9]), (216, [3, 5, 6, 8]), (108, [3, 5, 7, 7]), (1080, [3, 19]), (351/2, [4, 4, 5, 9]), (216, [4, 5, 5, 8]), (216, [4, 5, 6, 7]), (1080, [4, 18]), (108, [5, 5, 5, 7]), (108, [5, 5, 6, 6]), (-6390, [5, 17]), (1080, [6, 16]), (1080, [7, 15]), (1080, [8, 14]), (-870, [9, 13])]

def node92Piece63UnitOutput_sector0_chunk2 : RawPoly ℕ := [(1080, [10, 12]), (540, [11, 11])]

def node92Piece63UnitOutput_sector0 : RawPoly ℕ := [node92Piece63UnitOutput_sector0_chunk0, node92Piece63UnitOutput_sector0_chunk1, node92Piece63UnitOutput_sector0_chunk2].flatten

def node92Piece63UnitOutput : SectorVector := [(0, node92Piece63UnitOutput_sector0)]

theorem node92Piece63_check : neutralDirectS JR (-5) node92Piece63UnitInput = node92Piece63UnitOutput := by decide +kernel

theorem node92Piece63_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-5)
    (evaluate node92Piece63Input) = evaluate node92Piece63Output :=
  mode_of_scaled _ _ (32/3) node92Piece63UnitInput node92Piece63UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node92Piece63_check)

end VOA.Classification.COne.OrbC2h
