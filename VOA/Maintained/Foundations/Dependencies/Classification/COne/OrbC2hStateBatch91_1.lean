import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hDirectNeutral
import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hScalePieces
import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hAssemble
import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hStateNode19
import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hBounded
set_option maxSynthPendingDepth 3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option linter.style.longLine false
namespace VOA.Classification.COne.OrbC2h
open VOA VOA.LatGen VOA.LatGen.Triplet VOA.SparseRational PlusC2Eval PlusUnitary
  PlusC2 OrbC2c OrbC2e OrbC2f OrbC2g LatMod

def node91Piece16Input_sector0 : RawPoly ℕ := [(-440, [2, 2, 2, 4])]

def node91Piece16Input : SectorVector := [(0, node91Piece16Input_sector0)]
def node91Piece16Output_sector0_chunk0 : RawPoly ℕ := [(-1760, [1, 1, 1, 2, 2, 2, 4, 9]), (-5280, [1, 1, 2, 2, 2, 2, 4, 8]), (-5280, [1, 1, 2, 2, 2, 3, 4, 7]), (-5280, [1, 1, 2, 2, 2, 4, 4, 6]), (-2640, [1, 1, 2, 2, 2, 4, 5, 5]), (-21120, [1, 1, 2, 2, 2, 14]), (-31680, [1, 1, 2, 2, 4, 12]), (-5280, [1, 2, 2, 2, 2, 2, 4, 7]), (-10560, [1, 2, 2, 2, 2, 3, 4, 6]), (-10560, [1, 2, 2, 2, 2, 4, 4, 5]), (-42240, [1, 2, 2, 2, 2, 13]), (-5280, [1, 2, 2, 2, 3, 3, 4, 5]), (-5280, [1, 2, 2, 2, 3, 4, 4, 4]), (-42240, [1, 2, 2, 2, 3, 12]), (-66000, [1, 2, 2, 2, 4, 11]), (-42240, [1, 2, 2, 2, 5, 10]), (-42240, [1, 2, 2, 2, 6, 9]), (-42240, [1, 2, 2, 2, 7, 8]), (-63360, [1, 2, 2, 3, 4, 10]), (-63360, [1, 2, 2, 4, 4, 9]), (-63360, [1, 2, 2, 4, 5, 8]), (-63360, [1, 2, 2, 4, 6, 7]), (-253440, [1, 2, 2, 17]), (-126720, [1, 2, 4, 15])]

def node91Piece16Output_sector0_chunk1 : RawPoly ℕ := [(-1760, [2, 2, 2, 2, 2, 2, 4, 6]), (-5280, [2, 2, 2, 2, 2, 3, 4, 5]), (-2640, [2, 2, 2, 2, 2, 4, 4, 4]), (-21120, [2, 2, 2, 2, 2, 12]), (-5280, [2, 2, 2, 2, 3, 3, 4, 4]), (-42240, [2, 2, 2, 2, 3, 11]), (-54120, [2, 2, 2, 2, 4, 10]), (-42240, [2, 2, 2, 2, 5, 9]), (-42240, [2, 2, 2, 2, 6, 8]), (-21120, [2, 2, 2, 2, 7, 7]), (-440, [2, 2, 2, 3, 3, 3, 3, 4]), (-21120, [2, 2, 2, 3, 3, 10]), (-101200, [2, 2, 2, 3, 4, 9]), (-42240, [2, 2, 2, 3, 5, 8]), (-42240, [2, 2, 2, 3, 6, 7]), (-91080, [2, 2, 2, 4, 4, 8]), (-118800, [2, 2, 2, 4, 5, 7]), (-60500, [2, 2, 2, 4, 6, 6]), (-21120, [2, 2, 2, 5, 5, 6]), (564960, [2, 2, 2, 16]), (-31680, [2, 2, 3, 3, 4, 8]), (-63360, [2, 2, 3, 4, 4, 7]), (-63360, [2, 2, 3, 4, 5, 6]), (-253440, [2, 2, 3, 15])]

def node91Piece16Output_sector0_chunk2 : RawPoly ℕ := [(-31680, [2, 2, 4, 4, 4, 6]), (-31680, [2, 2, 4, 4, 5, 5]), (372240, [2, 2, 4, 14]), (-253440, [2, 2, 5, 13]), (-253440, [2, 2, 6, 12]), (-253440, [2, 2, 7, 11]), (-253440, [2, 2, 8, 10]), (-126720, [2, 2, 9, 9]), (-126720, [2, 3, 4, 13]), (-126720, [2, 4, 4, 12]), (-126720, [2, 4, 5, 11]), (-126720, [2, 4, 6, 10]), (-126720, [2, 4, 7, 9]), (-63360, [2, 4, 8, 8]), (-506880, [2, 20]), (-84480, [4, 18])]

def node91Piece16Output_sector0 : RawPoly ℕ := [node91Piece16Output_sector0_chunk0, node91Piece16Output_sector0_chunk1, node91Piece16Output_sector0_chunk2].flatten

def node91Piece16Output : SectorVector := [(0, node91Piece16Output_sector0)]

def node91Piece16UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [2, 2, 2, 4])]

def node91Piece16UnitInput_sector0 : RawPoly ℕ := [node91Piece16UnitInput_sector0_chunk0].flatten

def node91Piece16UnitInput : SectorVector := [(0, node91Piece16UnitInput_sector0)]

def node91Piece16UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 2, 2, 2, 4, 9]), (12, [1, 1, 2, 2, 2, 2, 4, 8]), (12, [1, 1, 2, 2, 2, 3, 4, 7]), (12, [1, 1, 2, 2, 2, 4, 4, 6]), (6, [1, 1, 2, 2, 2, 4, 5, 5]), (48, [1, 1, 2, 2, 2, 14]), (72, [1, 1, 2, 2, 4, 12]), (12, [1, 2, 2, 2, 2, 2, 4, 7]), (24, [1, 2, 2, 2, 2, 3, 4, 6]), (24, [1, 2, 2, 2, 2, 4, 4, 5]), (96, [1, 2, 2, 2, 2, 13]), (12, [1, 2, 2, 2, 3, 3, 4, 5]), (12, [1, 2, 2, 2, 3, 4, 4, 4]), (96, [1, 2, 2, 2, 3, 12]), (150, [1, 2, 2, 2, 4, 11]), (96, [1, 2, 2, 2, 5, 10]), (96, [1, 2, 2, 2, 6, 9]), (96, [1, 2, 2, 2, 7, 8]), (144, [1, 2, 2, 3, 4, 10]), (144, [1, 2, 2, 4, 4, 9]), (144, [1, 2, 2, 4, 5, 8]), (144, [1, 2, 2, 4, 6, 7]), (576, [1, 2, 2, 17]), (288, [1, 2, 4, 15])]

def node91Piece16UnitOutput_sector0_chunk1 : RawPoly ℕ := [(4, [2, 2, 2, 2, 2, 2, 4, 6]), (12, [2, 2, 2, 2, 2, 3, 4, 5]), (6, [2, 2, 2, 2, 2, 4, 4, 4]), (48, [2, 2, 2, 2, 2, 12]), (12, [2, 2, 2, 2, 3, 3, 4, 4]), (96, [2, 2, 2, 2, 3, 11]), (123, [2, 2, 2, 2, 4, 10]), (96, [2, 2, 2, 2, 5, 9]), (96, [2, 2, 2, 2, 6, 8]), (48, [2, 2, 2, 2, 7, 7]), (1, [2, 2, 2, 3, 3, 3, 3, 4]), (48, [2, 2, 2, 3, 3, 10]), (230, [2, 2, 2, 3, 4, 9]), (96, [2, 2, 2, 3, 5, 8]), (96, [2, 2, 2, 3, 6, 7]), (207, [2, 2, 2, 4, 4, 8]), (270, [2, 2, 2, 4, 5, 7]), (275/2, [2, 2, 2, 4, 6, 6]), (48, [2, 2, 2, 5, 5, 6]), (-1284, [2, 2, 2, 16]), (72, [2, 2, 3, 3, 4, 8]), (144, [2, 2, 3, 4, 4, 7]), (144, [2, 2, 3, 4, 5, 6]), (576, [2, 2, 3, 15])]

def node91Piece16UnitOutput_sector0_chunk2 : RawPoly ℕ := [(72, [2, 2, 4, 4, 4, 6]), (72, [2, 2, 4, 4, 5, 5]), (-846, [2, 2, 4, 14]), (576, [2, 2, 5, 13]), (576, [2, 2, 6, 12]), (576, [2, 2, 7, 11]), (576, [2, 2, 8, 10]), (288, [2, 2, 9, 9]), (288, [2, 3, 4, 13]), (288, [2, 4, 4, 12]), (288, [2, 4, 5, 11]), (288, [2, 4, 6, 10]), (288, [2, 4, 7, 9]), (144, [2, 4, 8, 8]), (1152, [2, 20]), (192, [4, 18])]

def node91Piece16UnitOutput_sector0 : RawPoly ℕ := [node91Piece16UnitOutput_sector0_chunk0, node91Piece16UnitOutput_sector0_chunk1, node91Piece16UnitOutput_sector0_chunk2].flatten

def node91Piece16UnitOutput : SectorVector := [(0, node91Piece16UnitOutput_sector0)]

theorem node91Piece16_check : neutralDirectS JR (-9) node91Piece16UnitInput = node91Piece16UnitOutput := by decide +kernel

theorem node91Piece16_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-9)
    (evaluate node91Piece16Input) = evaluate node91Piece16Output :=
  mode_of_scaled _ _ (-440) node91Piece16UnitInput node91Piece16UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node91Piece16_check)

def node91Piece17Input_sector0 : RawPoly ℕ := [(320/3, [2, 2, 3, 3])]

def node91Piece17Input : SectorVector := [(0, node91Piece17Input_sector0)]
def node91Piece17Output_sector0_chunk0 : RawPoly ℕ := [(1280/3, [1, 1, 1, 2, 2, 3, 3, 9]), (1280, [1, 1, 2, 2, 2, 3, 3, 8]), (1280, [1, 1, 2, 2, 3, 3, 3, 7]), (1280, [1, 1, 2, 2, 3, 3, 4, 6]), (640, [1, 1, 2, 2, 3, 3, 5, 5]), (7680, [1, 1, 2, 2, 3, 13]), (5120, [1, 1, 2, 3, 3, 12]), (1280, [1, 2, 2, 2, 2, 3, 3, 7]), (2560, [1, 2, 2, 2, 3, 3, 3, 6]), (2560, [1, 2, 2, 2, 3, 3, 4, 5]), (15360, [1, 2, 2, 2, 3, 12]), (1280, [1, 2, 2, 3, 3, 3, 3, 5]), (1280, [1, 2, 2, 3, 3, 3, 4, 4]), (16000, [1, 2, 2, 3, 3, 11]), (15360, [1, 2, 2, 3, 4, 10]), (15360, [1, 2, 2, 3, 5, 9]), (15360, [1, 2, 2, 3, 6, 8]), (7680, [1, 2, 2, 3, 7, 7]), (23040, [1, 2, 2, 17]), (10240, [1, 2, 3, 3, 3, 10]), (10240, [1, 2, 3, 3, 4, 9]), (10240, [1, 2, 3, 3, 5, 8]), (10240, [1, 2, 3, 3, 6, 7]), (61440, [1, 2, 3, 16])]

def node91Piece17Output_sector0_chunk1 : RawPoly ℕ := [(10240, [1, 3, 3, 15]), (1280/3, [2, 2, 2, 2, 2, 3, 3, 6]), (1280, [2, 2, 2, 2, 3, 3, 3, 5]), (640, [2, 2, 2, 2, 3, 3, 4, 4]), (7680, [2, 2, 2, 2, 3, 11]), (1280, [2, 2, 2, 3, 3, 3, 3, 4]), (15680, [2, 2, 2, 3, 3, 10]), (15360, [2, 2, 2, 3, 4, 9]), (15360, [2, 2, 2, 3, 5, 8]), (15360, [2, 2, 2, 3, 6, 7]), (23040, [2, 2, 2, 16]), (320/3, [2, 2, 3, 3, 3, 3, 3, 3]), (50560/3, [2, 2, 3, 3, 3, 9]), (27200, [2, 2, 3, 3, 4, 8]), (28800, [2, 2, 3, 3, 5, 7]), (44000/3, [2, 2, 3, 3, 6, 6]), (7680, [2, 2, 3, 4, 4, 7]), (15360, [2, 2, 3, 4, 5, 6]), (2560, [2, 2, 3, 5, 5, 5]), (-152320, [2, 2, 3, 15]), (23040, [2, 2, 4, 14]), (23040, [2, 2, 5, 13]), (23040, [2, 2, 6, 12]), (23040, [2, 2, 7, 11])]

def node91Piece17Output_sector0_chunk2 : RawPoly ℕ := [(23040, [2, 2, 8, 10]), (11520, [2, 2, 9, 9]), (5120, [2, 3, 3, 3, 3, 8]), (10240, [2, 3, 3, 3, 4, 7]), (10240, [2, 3, 3, 3, 5, 6]), (5120, [2, 3, 3, 4, 4, 6]), (5120, [2, 3, 3, 4, 5, 5]), (-49920, [2, 3, 3, 14]), (61440, [2, 3, 4, 13]), (61440, [2, 3, 5, 12]), (61440, [2, 3, 6, 11]), (61440, [2, 3, 7, 10]), (61440, [2, 3, 8, 9]), (92160, [2, 20]), (10240, [3, 3, 3, 13]), (10240, [3, 3, 4, 12]), (10240, [3, 3, 5, 11]), (10240, [3, 3, 6, 10]), (10240, [3, 3, 7, 9]), (5120, [3, 3, 8, 8]), (61440, [3, 19])]

def node91Piece17Output_sector0 : RawPoly ℕ := [node91Piece17Output_sector0_chunk0, node91Piece17Output_sector0_chunk1, node91Piece17Output_sector0_chunk2].flatten

def node91Piece17Output : SectorVector := [(0, node91Piece17Output_sector0)]

def node91Piece17UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [2, 2, 3, 3])]

def node91Piece17UnitInput_sector0 : RawPoly ℕ := [node91Piece17UnitInput_sector0_chunk0].flatten

def node91Piece17UnitInput : SectorVector := [(0, node91Piece17UnitInput_sector0)]

def node91Piece17UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 2, 2, 3, 3, 9]), (12, [1, 1, 2, 2, 2, 3, 3, 8]), (12, [1, 1, 2, 2, 3, 3, 3, 7]), (12, [1, 1, 2, 2, 3, 3, 4, 6]), (6, [1, 1, 2, 2, 3, 3, 5, 5]), (72, [1, 1, 2, 2, 3, 13]), (48, [1, 1, 2, 3, 3, 12]), (12, [1, 2, 2, 2, 2, 3, 3, 7]), (24, [1, 2, 2, 2, 3, 3, 3, 6]), (24, [1, 2, 2, 2, 3, 3, 4, 5]), (144, [1, 2, 2, 2, 3, 12]), (12, [1, 2, 2, 3, 3, 3, 3, 5]), (12, [1, 2, 2, 3, 3, 3, 4, 4]), (150, [1, 2, 2, 3, 3, 11]), (144, [1, 2, 2, 3, 4, 10]), (144, [1, 2, 2, 3, 5, 9]), (144, [1, 2, 2, 3, 6, 8]), (72, [1, 2, 2, 3, 7, 7]), (216, [1, 2, 2, 17]), (96, [1, 2, 3, 3, 3, 10]), (96, [1, 2, 3, 3, 4, 9]), (96, [1, 2, 3, 3, 5, 8]), (96, [1, 2, 3, 3, 6, 7]), (576, [1, 2, 3, 16])]

def node91Piece17UnitOutput_sector0_chunk1 : RawPoly ℕ := [(96, [1, 3, 3, 15]), (4, [2, 2, 2, 2, 2, 3, 3, 6]), (12, [2, 2, 2, 2, 3, 3, 3, 5]), (6, [2, 2, 2, 2, 3, 3, 4, 4]), (72, [2, 2, 2, 2, 3, 11]), (12, [2, 2, 2, 3, 3, 3, 3, 4]), (147, [2, 2, 2, 3, 3, 10]), (144, [2, 2, 2, 3, 4, 9]), (144, [2, 2, 2, 3, 5, 8]), (144, [2, 2, 2, 3, 6, 7]), (216, [2, 2, 2, 16]), (1, [2, 2, 3, 3, 3, 3, 3, 3]), (158, [2, 2, 3, 3, 3, 9]), (255, [2, 2, 3, 3, 4, 8]), (270, [2, 2, 3, 3, 5, 7]), (275/2, [2, 2, 3, 3, 6, 6]), (72, [2, 2, 3, 4, 4, 7]), (144, [2, 2, 3, 4, 5, 6]), (24, [2, 2, 3, 5, 5, 5]), (-1428, [2, 2, 3, 15]), (216, [2, 2, 4, 14]), (216, [2, 2, 5, 13]), (216, [2, 2, 6, 12]), (216, [2, 2, 7, 11])]

def node91Piece17UnitOutput_sector0_chunk2 : RawPoly ℕ := [(216, [2, 2, 8, 10]), (108, [2, 2, 9, 9]), (48, [2, 3, 3, 3, 3, 8]), (96, [2, 3, 3, 3, 4, 7]), (96, [2, 3, 3, 3, 5, 6]), (48, [2, 3, 3, 4, 4, 6]), (48, [2, 3, 3, 4, 5, 5]), (-468, [2, 3, 3, 14]), (576, [2, 3, 4, 13]), (576, [2, 3, 5, 12]), (576, [2, 3, 6, 11]), (576, [2, 3, 7, 10]), (576, [2, 3, 8, 9]), (864, [2, 20]), (96, [3, 3, 3, 13]), (96, [3, 3, 4, 12]), (96, [3, 3, 5, 11]), (96, [3, 3, 6, 10]), (96, [3, 3, 7, 9]), (48, [3, 3, 8, 8]), (576, [3, 19])]

def node91Piece17UnitOutput_sector0 : RawPoly ℕ := [node91Piece17UnitOutput_sector0_chunk0, node91Piece17UnitOutput_sector0_chunk1, node91Piece17UnitOutput_sector0_chunk2].flatten

def node91Piece17UnitOutput : SectorVector := [(0, node91Piece17UnitOutput_sector0)]

theorem node91Piece17_check : neutralDirectS JR (-9) node91Piece17UnitInput = node91Piece17UnitOutput := by decide +kernel

theorem node91Piece17_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-9)
    (evaluate node91Piece17Input) = evaluate node91Piece17Output :=
  mode_of_scaled _ _ (320/3) node91Piece17UnitInput node91Piece17UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node91Piece17_check)

def node91Piece18Input_sector0 : RawPoly ℕ := [(-120, [2, 8])]

def node91Piece18Input : SectorVector := [(0, node91Piece18Input_sector0)]
def node91Piece18Output_sector0_chunk0 : RawPoly ℕ := [(-480, [1, 1, 1, 2, 8, 9]), (-1440, [1, 1, 2, 2, 8, 8]), (-1440, [1, 1, 2, 3, 7, 8]), (-1440, [1, 1, 2, 4, 6, 8]), (-720, [1, 1, 2, 5, 5, 8]), (-11520, [1, 1, 2, 18]), (-2880, [1, 1, 8, 12]), (-1440, [1, 2, 2, 2, 7, 8]), (-2880, [1, 2, 2, 3, 6, 8]), (-2880, [1, 2, 2, 4, 5, 8]), (-23040, [1, 2, 2, 17]), (-1440, [1, 2, 3, 3, 5, 8]), (-1440, [1, 2, 3, 4, 4, 8]), (-23040, [1, 2, 3, 16]), (-23040, [1, 2, 4, 15]), (-23040, [1, 2, 5, 14]), (-23040, [1, 2, 6, 13]), (-23040, [1, 2, 7, 12]), (-18000, [1, 2, 8, 11]), (-23040, [1, 2, 9, 10]), (-5760, [1, 3, 8, 10]), (-5760, [1, 4, 8, 9]), (-5760, [1, 5, 8, 8]), (-5760, [1, 6, 7, 8])]

def node91Piece18Output_sector0_chunk1 : RawPoly ℕ := [(-46080, [1, 21]), (-480, [2, 2, 2, 2, 6, 8]), (-1440, [2, 2, 2, 3, 5, 8]), (-720, [2, 2, 2, 4, 4, 8]), (-11520, [2, 2, 2, 16]), (-1440, [2, 2, 3, 3, 4, 8]), (-23040, [2, 2, 3, 15]), (-23040, [2, 2, 4, 14]), (-23040, [2, 2, 5, 13]), (-23040, [2, 2, 6, 12]), (-23040, [2, 2, 7, 11]), (-20520, [2, 2, 8, 10]), (-11520, [2, 2, 9, 9]), (-120, [2, 3, 3, 3, 3, 8]), (-11520, [2, 3, 3, 14]), (-23040, [2, 3, 4, 13]), (-23040, [2, 3, 5, 12]), (-23040, [2, 3, 6, 11]), (-23040, [2, 3, 7, 10]), (-27600, [2, 3, 8, 9]), (-11520, [2, 4, 4, 12]), (-23040, [2, 4, 5, 11]), (-23040, [2, 4, 6, 10]), (-23040, [2, 4, 7, 9])]

def node91Piece18Output_sector0_chunk2 : RawPoly ℕ := [(-19080, [2, 4, 8, 8]), (-11520, [2, 5, 5, 10]), (-23040, [2, 5, 6, 9]), (-32400, [2, 5, 7, 8]), (-16500, [2, 6, 6, 8]), (-11520, [2, 6, 7, 7]), (861120, [2, 20]), (-2880, [3, 3, 8, 8]), (-5760, [3, 4, 7, 8]), (-5760, [3, 5, 6, 8]), (-46080, [3, 19]), (-2880, [4, 4, 6, 8]), (-2880, [4, 5, 5, 8]), (-46080, [4, 18]), (-46080, [5, 17]), (-46080, [6, 16]), (-46080, [7, 15]), (22320, [8, 14]), (-46080, [9, 13]), (-46080, [10, 12]), (-23040, [11, 11])]

def node91Piece18Output_sector0 : RawPoly ℕ := [node91Piece18Output_sector0_chunk0, node91Piece18Output_sector0_chunk1, node91Piece18Output_sector0_chunk2].flatten

def node91Piece18Output : SectorVector := [(0, node91Piece18Output_sector0)]

def node91Piece18UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [2, 8])]

def node91Piece18UnitInput_sector0 : RawPoly ℕ := [node91Piece18UnitInput_sector0_chunk0].flatten

def node91Piece18UnitInput : SectorVector := [(0, node91Piece18UnitInput_sector0)]

def node91Piece18UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 2, 8, 9]), (12, [1, 1, 2, 2, 8, 8]), (12, [1, 1, 2, 3, 7, 8]), (12, [1, 1, 2, 4, 6, 8]), (6, [1, 1, 2, 5, 5, 8]), (96, [1, 1, 2, 18]), (24, [1, 1, 8, 12]), (12, [1, 2, 2, 2, 7, 8]), (24, [1, 2, 2, 3, 6, 8]), (24, [1, 2, 2, 4, 5, 8]), (192, [1, 2, 2, 17]), (12, [1, 2, 3, 3, 5, 8]), (12, [1, 2, 3, 4, 4, 8]), (192, [1, 2, 3, 16]), (192, [1, 2, 4, 15]), (192, [1, 2, 5, 14]), (192, [1, 2, 6, 13]), (192, [1, 2, 7, 12]), (150, [1, 2, 8, 11]), (192, [1, 2, 9, 10]), (48, [1, 3, 8, 10]), (48, [1, 4, 8, 9]), (48, [1, 5, 8, 8]), (48, [1, 6, 7, 8])]

def node91Piece18UnitOutput_sector0_chunk1 : RawPoly ℕ := [(384, [1, 21]), (4, [2, 2, 2, 2, 6, 8]), (12, [2, 2, 2, 3, 5, 8]), (6, [2, 2, 2, 4, 4, 8]), (96, [2, 2, 2, 16]), (12, [2, 2, 3, 3, 4, 8]), (192, [2, 2, 3, 15]), (192, [2, 2, 4, 14]), (192, [2, 2, 5, 13]), (192, [2, 2, 6, 12]), (192, [2, 2, 7, 11]), (171, [2, 2, 8, 10]), (96, [2, 2, 9, 9]), (1, [2, 3, 3, 3, 3, 8]), (96, [2, 3, 3, 14]), (192, [2, 3, 4, 13]), (192, [2, 3, 5, 12]), (192, [2, 3, 6, 11]), (192, [2, 3, 7, 10]), (230, [2, 3, 8, 9]), (96, [2, 4, 4, 12]), (192, [2, 4, 5, 11]), (192, [2, 4, 6, 10]), (192, [2, 4, 7, 9])]

def node91Piece18UnitOutput_sector0_chunk2 : RawPoly ℕ := [(159, [2, 4, 8, 8]), (96, [2, 5, 5, 10]), (192, [2, 5, 6, 9]), (270, [2, 5, 7, 8]), (275/2, [2, 6, 6, 8]), (96, [2, 6, 7, 7]), (-7176, [2, 20]), (24, [3, 3, 8, 8]), (48, [3, 4, 7, 8]), (48, [3, 5, 6, 8]), (384, [3, 19]), (24, [4, 4, 6, 8]), (24, [4, 5, 5, 8]), (384, [4, 18]), (384, [5, 17]), (384, [6, 16]), (384, [7, 15]), (-186, [8, 14]), (384, [9, 13]), (384, [10, 12]), (192, [11, 11])]

def node91Piece18UnitOutput_sector0 : RawPoly ℕ := [node91Piece18UnitOutput_sector0_chunk0, node91Piece18UnitOutput_sector0_chunk1, node91Piece18UnitOutput_sector0_chunk2].flatten

def node91Piece18UnitOutput : SectorVector := [(0, node91Piece18UnitOutput_sector0)]

theorem node91Piece18_check : neutralDirectS JR (-9) node91Piece18UnitInput = node91Piece18UnitOutput := by decide +kernel

theorem node91Piece18_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-9)
    (evaluate node91Piece18Input) = evaluate node91Piece18Output :=
  mode_of_scaled _ _ (-120) node91Piece18UnitInput node91Piece18UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node91Piece18_check)

def node91Piece19Input_sector0 : RawPoly ℕ := [(960/7, [3, 7])]

def node91Piece19Input : SectorVector := [(0, node91Piece19Input_sector0)]
def node91Piece19Output_sector0_chunk0 : RawPoly ℕ := [(3840/7, [1, 1, 1, 3, 7, 9]), (11520/7, [1, 1, 2, 3, 7, 8]), (11520/7, [1, 1, 3, 3, 7, 7]), (11520/7, [1, 1, 3, 4, 6, 7]), (5760/7, [1, 1, 3, 5, 5, 7]), (11520, [1, 1, 3, 17]), (34560/7, [1, 1, 7, 13]), (11520/7, [1, 2, 2, 3, 7, 7]), (23040/7, [1, 2, 3, 3, 6, 7]), (23040/7, [1, 2, 3, 4, 5, 7]), (23040, [1, 2, 3, 16]), (69120/7, [1, 2, 7, 12]), (11520/7, [1, 3, 3, 3, 5, 7]), (11520/7, [1, 3, 3, 4, 4, 7]), (23040, [1, 3, 3, 15]), (23040, [1, 3, 4, 14]), (23040, [1, 3, 5, 13]), (23040, [1, 3, 6, 12]), (144000/7, [1, 3, 7, 11]), (23040, [1, 3, 8, 10]), (11520, [1, 3, 9, 9]), (69120/7, [1, 4, 7, 10]), (69120/7, [1, 5, 7, 9]), (69120/7, [1, 6, 7, 8])]

def node91Piece19Output_sector0_chunk1 : RawPoly ℕ := [(34560/7, [1, 7, 7, 7]), (69120, [1, 21]), (3840/7, [2, 2, 2, 3, 6, 7]), (11520/7, [2, 2, 3, 3, 5, 7]), (5760/7, [2, 2, 3, 4, 4, 7]), (11520, [2, 2, 3, 15]), (34560/7, [2, 2, 7, 11]), (11520/7, [2, 3, 3, 3, 4, 7]), (23040, [2, 3, 3, 14]), (23040, [2, 3, 4, 13]), (23040, [2, 3, 5, 12]), (23040, [2, 3, 6, 11]), (187200/7, [2, 3, 7, 10]), (23040, [2, 3, 8, 9]), (69120/7, [2, 4, 7, 9]), (69120/7, [2, 5, 7, 8]), (69120/7, [2, 6, 7, 7]), (69120, [2, 20]), (960/7, [3, 3, 3, 3, 3, 7]), (11520, [3, 3, 3, 13]), (23040, [3, 3, 4, 12]), (23040, [3, 3, 5, 11]), (23040, [3, 3, 6, 10]), (186240/7, [3, 3, 7, 9])]

def node91Piece19Output_sector0_chunk2 : RawPoly ℕ := [(11520, [3, 3, 8, 8]), (11520, [3, 4, 4, 11]), (23040, [3, 4, 5, 10]), (23040, [3, 4, 6, 9]), (244800/7, [3, 4, 7, 8]), (11520, [3, 5, 5, 9]), (23040, [3, 5, 6, 8]), (178560/7, [3, 5, 7, 7]), (132000/7, [3, 6, 6, 7]), (-708480, [3, 19]), (34560/7, [4, 4, 7, 7]), (69120/7, [4, 5, 6, 7]), (69120, [4, 18]), (11520/7, [5, 5, 5, 7]), (69120, [5, 17]), (69120, [6, 16]), (-581760/7, [7, 15]), (69120, [8, 14]), (69120, [9, 13]), (69120, [10, 12]), (34560, [11, 11])]

def node91Piece19Output_sector0 : RawPoly ℕ := [node91Piece19Output_sector0_chunk0, node91Piece19Output_sector0_chunk1, node91Piece19Output_sector0_chunk2].flatten

def node91Piece19Output : SectorVector := [(0, node91Piece19Output_sector0)]

def node91Piece19UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [3, 7])]

def node91Piece19UnitInput_sector0 : RawPoly ℕ := [node91Piece19UnitInput_sector0_chunk0].flatten

def node91Piece19UnitInput : SectorVector := [(0, node91Piece19UnitInput_sector0)]

def node91Piece19UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 3, 7, 9]), (12, [1, 1, 2, 3, 7, 8]), (12, [1, 1, 3, 3, 7, 7]), (12, [1, 1, 3, 4, 6, 7]), (6, [1, 1, 3, 5, 5, 7]), (84, [1, 1, 3, 17]), (36, [1, 1, 7, 13]), (12, [1, 2, 2, 3, 7, 7]), (24, [1, 2, 3, 3, 6, 7]), (24, [1, 2, 3, 4, 5, 7]), (168, [1, 2, 3, 16]), (72, [1, 2, 7, 12]), (12, [1, 3, 3, 3, 5, 7]), (12, [1, 3, 3, 4, 4, 7]), (168, [1, 3, 3, 15]), (168, [1, 3, 4, 14]), (168, [1, 3, 5, 13]), (168, [1, 3, 6, 12]), (150, [1, 3, 7, 11]), (168, [1, 3, 8, 10]), (84, [1, 3, 9, 9]), (72, [1, 4, 7, 10]), (72, [1, 5, 7, 9]), (72, [1, 6, 7, 8])]

def node91Piece19UnitOutput_sector0_chunk1 : RawPoly ℕ := [(36, [1, 7, 7, 7]), (504, [1, 21]), (4, [2, 2, 2, 3, 6, 7]), (12, [2, 2, 3, 3, 5, 7]), (6, [2, 2, 3, 4, 4, 7]), (84, [2, 2, 3, 15]), (36, [2, 2, 7, 11]), (12, [2, 3, 3, 3, 4, 7]), (168, [2, 3, 3, 14]), (168, [2, 3, 4, 13]), (168, [2, 3, 5, 12]), (168, [2, 3, 6, 11]), (195, [2, 3, 7, 10]), (168, [2, 3, 8, 9]), (72, [2, 4, 7, 9]), (72, [2, 5, 7, 8]), (72, [2, 6, 7, 7]), (504, [2, 20]), (1, [3, 3, 3, 3, 3, 7]), (84, [3, 3, 3, 13]), (168, [3, 3, 4, 12]), (168, [3, 3, 5, 11]), (168, [3, 3, 6, 10]), (194, [3, 3, 7, 9])]

def node91Piece19UnitOutput_sector0_chunk2 : RawPoly ℕ := [(84, [3, 3, 8, 8]), (84, [3, 4, 4, 11]), (168, [3, 4, 5, 10]), (168, [3, 4, 6, 9]), (255, [3, 4, 7, 8]), (84, [3, 5, 5, 9]), (168, [3, 5, 6, 8]), (186, [3, 5, 7, 7]), (275/2, [3, 6, 6, 7]), (-5166, [3, 19]), (36, [4, 4, 7, 7]), (72, [4, 5, 6, 7]), (504, [4, 18]), (12, [5, 5, 5, 7]), (504, [5, 17]), (504, [6, 16]), (-606, [7, 15]), (504, [8, 14]), (504, [9, 13]), (504, [10, 12]), (252, [11, 11])]

def node91Piece19UnitOutput_sector0 : RawPoly ℕ := [node91Piece19UnitOutput_sector0_chunk0, node91Piece19UnitOutput_sector0_chunk1, node91Piece19UnitOutput_sector0_chunk2].flatten

def node91Piece19UnitOutput : SectorVector := [(0, node91Piece19UnitOutput_sector0)]

theorem node91Piece19_check : neutralDirectS JR (-9) node91Piece19UnitInput = node91Piece19UnitOutput := by decide +kernel

theorem node91Piece19_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-9)
    (evaluate node91Piece19Input) = evaluate node91Piece19Output :=
  mode_of_scaled _ _ (960/7) node91Piece19UnitInput node91Piece19UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node91Piece19_check)

def node91Piece20Input_sector0 : RawPoly ℕ := [(-80, [4, 6])]

def node91Piece20Input : SectorVector := [(0, node91Piece20Input_sector0)]
def node91Piece20Output_sector0_chunk0 : RawPoly ℕ := [(-320, [1, 1, 1, 4, 6, 9]), (-960, [1, 1, 2, 4, 6, 8]), (-960, [1, 1, 3, 4, 6, 7]), (-960, [1, 1, 4, 4, 6, 6]), (-480, [1, 1, 4, 5, 5, 6]), (-5760, [1, 1, 4, 16]), (-3840, [1, 1, 6, 14]), (-960, [1, 2, 2, 4, 6, 7]), (-1920, [1, 2, 3, 4, 6, 6]), (-1920, [1, 2, 4, 4, 5, 6]), (-11520, [1, 2, 4, 15]), (-7680, [1, 2, 6, 13]), (-960, [1, 3, 3, 4, 5, 6]), (-960, [1, 3, 4, 4, 4, 6]), (-11520, [1, 3, 4, 14]), (-7680, [1, 3, 6, 12]), (-11520, [1, 4, 4, 13]), (-11520, [1, 4, 5, 12]), (-12000, [1, 4, 6, 11]), (-11520, [1, 4, 7, 10]), (-11520, [1, 4, 8, 9]), (-7680, [1, 5, 6, 10]), (-7680, [1, 6, 6, 9]), (-7680, [1, 6, 7, 8])]

def node91Piece20Output_sector0_chunk1 : RawPoly ℕ := [(-46080, [1, 21]), (-320, [2, 2, 2, 4, 6, 6]), (-960, [2, 2, 3, 4, 5, 6]), (-480, [2, 2, 4, 4, 4, 6]), (-5760, [2, 2, 4, 14]), (-3840, [2, 2, 6, 12]), (-960, [2, 3, 3, 4, 4, 6]), (-11520, [2, 3, 4, 13]), (-7680, [2, 3, 6, 11]), (-11520, [2, 4, 4, 12]), (-11520, [2, 4, 5, 11]), (-15600, [2, 4, 6, 10]), (-11520, [2, 4, 7, 9]), (-5760, [2, 4, 8, 8]), (-7680, [2, 5, 6, 9]), (-7680, [2, 6, 6, 8]), (-3840, [2, 6, 7, 7]), (-46080, [2, 20]), (-80, [3, 3, 3, 3, 4, 6]), (-5760, [3, 3, 4, 12]), (-3840, [3, 3, 6, 10]), (-11520, [3, 4, 4, 11]), (-11520, [3, 4, 5, 10]), (-18400, [3, 4, 6, 9])]

def node91Piece20Output_sector0_chunk2 : RawPoly ℕ := [(-11520, [3, 4, 7, 8]), (-7680, [3, 5, 6, 8]), (-7680, [3, 6, 6, 7]), (-46080, [3, 19]), (-5760, [4, 4, 4, 10]), (-11520, [4, 4, 5, 9]), (-16560, [4, 4, 6, 8]), (-5760, [4, 4, 7, 7]), (-5760, [4, 5, 5, 8]), (-21600, [4, 5, 6, 7]), (-7160, [4, 6, 6, 6]), (282720, [4, 18]), (-3840, [5, 5, 6, 6]), (-46080, [5, 17]), (102720, [6, 16]), (-46080, [7, 15]), (-46080, [8, 14]), (-46080, [9, 13]), (-46080, [10, 12]), (-23040, [11, 11])]

def node91Piece20Output_sector0 : RawPoly ℕ := [node91Piece20Output_sector0_chunk0, node91Piece20Output_sector0_chunk1, node91Piece20Output_sector0_chunk2].flatten

def node91Piece20Output : SectorVector := [(0, node91Piece20Output_sector0)]

def node91Piece20UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [4, 6])]

def node91Piece20UnitInput_sector0 : RawPoly ℕ := [node91Piece20UnitInput_sector0_chunk0].flatten

def node91Piece20UnitInput : SectorVector := [(0, node91Piece20UnitInput_sector0)]

def node91Piece20UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 4, 6, 9]), (12, [1, 1, 2, 4, 6, 8]), (12, [1, 1, 3, 4, 6, 7]), (12, [1, 1, 4, 4, 6, 6]), (6, [1, 1, 4, 5, 5, 6]), (72, [1, 1, 4, 16]), (48, [1, 1, 6, 14]), (12, [1, 2, 2, 4, 6, 7]), (24, [1, 2, 3, 4, 6, 6]), (24, [1, 2, 4, 4, 5, 6]), (144, [1, 2, 4, 15]), (96, [1, 2, 6, 13]), (12, [1, 3, 3, 4, 5, 6]), (12, [1, 3, 4, 4, 4, 6]), (144, [1, 3, 4, 14]), (96, [1, 3, 6, 12]), (144, [1, 4, 4, 13]), (144, [1, 4, 5, 12]), (150, [1, 4, 6, 11]), (144, [1, 4, 7, 10]), (144, [1, 4, 8, 9]), (96, [1, 5, 6, 10]), (96, [1, 6, 6, 9]), (96, [1, 6, 7, 8])]

def node91Piece20UnitOutput_sector0_chunk1 : RawPoly ℕ := [(576, [1, 21]), (4, [2, 2, 2, 4, 6, 6]), (12, [2, 2, 3, 4, 5, 6]), (6, [2, 2, 4, 4, 4, 6]), (72, [2, 2, 4, 14]), (48, [2, 2, 6, 12]), (12, [2, 3, 3, 4, 4, 6]), (144, [2, 3, 4, 13]), (96, [2, 3, 6, 11]), (144, [2, 4, 4, 12]), (144, [2, 4, 5, 11]), (195, [2, 4, 6, 10]), (144, [2, 4, 7, 9]), (72, [2, 4, 8, 8]), (96, [2, 5, 6, 9]), (96, [2, 6, 6, 8]), (48, [2, 6, 7, 7]), (576, [2, 20]), (1, [3, 3, 3, 3, 4, 6]), (72, [3, 3, 4, 12]), (48, [3, 3, 6, 10]), (144, [3, 4, 4, 11]), (144, [3, 4, 5, 10]), (230, [3, 4, 6, 9])]

def node91Piece20UnitOutput_sector0_chunk2 : RawPoly ℕ := [(144, [3, 4, 7, 8]), (96, [3, 5, 6, 8]), (96, [3, 6, 6, 7]), (576, [3, 19]), (72, [4, 4, 4, 10]), (144, [4, 4, 5, 9]), (207, [4, 4, 6, 8]), (72, [4, 4, 7, 7]), (72, [4, 5, 5, 8]), (270, [4, 5, 6, 7]), (179/2, [4, 6, 6, 6]), (-3534, [4, 18]), (48, [5, 5, 6, 6]), (576, [5, 17]), (-1284, [6, 16]), (576, [7, 15]), (576, [8, 14]), (576, [9, 13]), (576, [10, 12]), (288, [11, 11])]

def node91Piece20UnitOutput_sector0 : RawPoly ℕ := [node91Piece20UnitOutput_sector0_chunk0, node91Piece20UnitOutput_sector0_chunk1, node91Piece20UnitOutput_sector0_chunk2].flatten

def node91Piece20UnitOutput : SectorVector := [(0, node91Piece20UnitOutput_sector0)]

theorem node91Piece20_check : neutralDirectS JR (-9) node91Piece20UnitInput = node91Piece20UnitOutput := by decide +kernel

theorem node91Piece20_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-9)
    (evaluate node91Piece20Input) = evaluate node91Piece20Output :=
  mode_of_scaled _ _ (-80) node91Piece20UnitInput node91Piece20UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node91Piece20_check)

def node91Piece21Input_sector0 : RawPoly ℕ := [(96/5, [5, 5])]

def node91Piece21Input : SectorVector := [(0, node91Piece21Input_sector0)]
def node91Piece21Output_sector0_chunk0 : RawPoly ℕ := [(384/5, [1, 1, 1, 5, 5, 9]), (1152/5, [1, 1, 2, 5, 5, 8]), (1152/5, [1, 1, 3, 5, 5, 7]), (1152/5, [1, 1, 4, 5, 5, 6]), (576/5, [1, 1, 5, 5, 5, 5]), (2304, [1, 1, 5, 15]), (1152/5, [1, 2, 2, 5, 5, 7]), (2304/5, [1, 2, 3, 5, 5, 6]), (2304/5, [1, 2, 4, 5, 5, 5]), (4608, [1, 2, 5, 14]), (1152/5, [1, 3, 3, 5, 5, 5]), (1152/5, [1, 3, 4, 4, 5, 5]), (4608, [1, 3, 5, 13]), (4608, [1, 4, 5, 12]), (2880, [1, 5, 5, 11]), (4608, [1, 5, 6, 10]), (4608, [1, 5, 7, 9]), (2304, [1, 5, 8, 8]), (11520, [1, 21]), (384/5, [2, 2, 2, 5, 5, 6]), (1152/5, [2, 2, 3, 5, 5, 5]), (576/5, [2, 2, 4, 4, 5, 5]), (2304, [2, 2, 5, 13]), (1152/5, [2, 3, 3, 4, 5, 5])]

def node91Piece21Output_sector0_chunk1 : RawPoly ℕ := [(4608, [2, 3, 5, 12]), (4608, [2, 4, 5, 11]), (3744, [2, 5, 5, 10]), (4608, [2, 5, 6, 9]), (4608, [2, 5, 7, 8]), (11520, [2, 20]), (96/5, [3, 3, 3, 3, 5, 5]), (2304, [3, 3, 5, 11]), (4608, [3, 4, 5, 10]), (4416, [3, 5, 5, 9]), (4608, [3, 5, 6, 8]), (2304, [3, 5, 7, 7]), (11520, [3, 19]), (2304, [4, 4, 5, 9]), (4896, [4, 5, 5, 8]), (4608, [4, 5, 6, 7]), (11520, [4, 18]), (2880, [5, 5, 5, 7]), (2640, [5, 5, 6, 6]), (-97920, [5, 17]), (11520, [6, 16]), (11520, [7, 15]), (11520, [8, 14]), (11520, [9, 13])]

def node91Piece21Output_sector0_chunk2 : RawPoly ℕ := [(11520, [10, 12]), (5760, [11, 11])]

def node91Piece21Output_sector0 : RawPoly ℕ := [node91Piece21Output_sector0_chunk0, node91Piece21Output_sector0_chunk1, node91Piece21Output_sector0_chunk2].flatten

def node91Piece21Output : SectorVector := [(0, node91Piece21Output_sector0)]

def node91Piece21UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [5, 5])]

def node91Piece21UnitInput_sector0 : RawPoly ℕ := [node91Piece21UnitInput_sector0_chunk0].flatten

def node91Piece21UnitInput : SectorVector := [(0, node91Piece21UnitInput_sector0)]

def node91Piece21UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 5, 5, 9]), (12, [1, 1, 2, 5, 5, 8]), (12, [1, 1, 3, 5, 5, 7]), (12, [1, 1, 4, 5, 5, 6]), (6, [1, 1, 5, 5, 5, 5]), (120, [1, 1, 5, 15]), (12, [1, 2, 2, 5, 5, 7]), (24, [1, 2, 3, 5, 5, 6]), (24, [1, 2, 4, 5, 5, 5]), (240, [1, 2, 5, 14]), (12, [1, 3, 3, 5, 5, 5]), (12, [1, 3, 4, 4, 5, 5]), (240, [1, 3, 5, 13]), (240, [1, 4, 5, 12]), (150, [1, 5, 5, 11]), (240, [1, 5, 6, 10]), (240, [1, 5, 7, 9]), (120, [1, 5, 8, 8]), (600, [1, 21]), (4, [2, 2, 2, 5, 5, 6]), (12, [2, 2, 3, 5, 5, 5]), (6, [2, 2, 4, 4, 5, 5]), (120, [2, 2, 5, 13]), (12, [2, 3, 3, 4, 5, 5])]

def node91Piece21UnitOutput_sector0_chunk1 : RawPoly ℕ := [(240, [2, 3, 5, 12]), (240, [2, 4, 5, 11]), (195, [2, 5, 5, 10]), (240, [2, 5, 6, 9]), (240, [2, 5, 7, 8]), (600, [2, 20]), (1, [3, 3, 3, 3, 5, 5]), (120, [3, 3, 5, 11]), (240, [3, 4, 5, 10]), (230, [3, 5, 5, 9]), (240, [3, 5, 6, 8]), (120, [3, 5, 7, 7]), (600, [3, 19]), (120, [4, 4, 5, 9]), (255, [4, 5, 5, 8]), (240, [4, 5, 6, 7]), (600, [4, 18]), (150, [5, 5, 5, 7]), (275/2, [5, 5, 6, 6]), (-5100, [5, 17]), (600, [6, 16]), (600, [7, 15]), (600, [8, 14]), (600, [9, 13])]

def node91Piece21UnitOutput_sector0_chunk2 : RawPoly ℕ := [(600, [10, 12]), (300, [11, 11])]

def node91Piece21UnitOutput_sector0 : RawPoly ℕ := [node91Piece21UnitOutput_sector0_chunk0, node91Piece21UnitOutput_sector0_chunk1, node91Piece21UnitOutput_sector0_chunk2].flatten

def node91Piece21UnitOutput : SectorVector := [(0, node91Piece21UnitOutput_sector0)]

theorem node91Piece21_check : neutralDirectS JR (-9) node91Piece21UnitInput = node91Piece21UnitOutput := by decide +kernel

theorem node91Piece21_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-9)
    (evaluate node91Piece21Input) = evaluate node91Piece21Output :=
  mode_of_scaled _ _ (96/5) node91Piece21UnitInput node91Piece21UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralDirect_value JR _ _ _ node91Piece21_check)

end VOA.Classification.COne.OrbC2h
