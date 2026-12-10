import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hScalePieces
import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hAssemble
import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hStateNode16
import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hBounded
set_option maxSynthPendingDepth 3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option linter.style.longLine false
namespace VOA.Classification.COne.OrbC2h
open VOA VOA.LatGen VOA.LatGen.Triplet VOA.SparseRational PlusC2Eval PlusUnitary
  PlusC2 OrbC2c OrbC2e OrbC2f OrbC2g LatMod

def node20Piece16Input_sector0 : RawPoly ℕ := [(-350, [1, 1, 1, 2, 4, 4])]

def node20Piece16Input : SectorVector := [(0, node20Piece16Input_sector0)]
def node20Piece16Output_sector0_chunk0 : RawPoly ℕ := [(-1400, [1, 1, 1, 1, 1, 1, 2, 4, 4, 4]), (-4200, [1, 1, 1, 1, 1, 2, 2, 3, 4, 4]), (-33600, [1, 1, 1, 1, 1, 2, 4, 9]), (-8400, [1, 1, 1, 1, 1, 4, 4, 7]), (-1400, [1, 1, 1, 1, 2, 2, 2, 2, 4, 4]), (-67200, [1, 1, 1, 1, 2, 2, 4, 8]), (-67200, [1, 1, 1, 1, 2, 3, 4, 7]), (-89600, [1, 1, 1, 1, 2, 4, 4, 6]), (-33600, [1, 1, 1, 1, 2, 4, 5, 5]), (-134400, [1, 1, 1, 1, 2, 14]), (-16800, [1, 1, 1, 1, 3, 4, 4, 5]), (-8400, [1, 1, 1, 1, 4, 4, 4, 4]), (-134400, [1, 1, 1, 1, 4, 12]), (-33600, [1, 1, 1, 2, 2, 2, 4, 7]), (-67200, [1, 1, 1, 2, 2, 3, 4, 6]), (-100800, [1, 1, 1, 2, 2, 4, 4, 5]), (-134400, [1, 1, 1, 2, 2, 13]), (-33600, [1, 1, 1, 2, 3, 3, 4, 5]), (-79100, [1, 1, 1, 2, 3, 4, 4, 4]), (-134400, [1, 1, 1, 2, 3, 12]), (285600, [1, 1, 1, 2, 4, 11]), (-134400, [1, 1, 1, 2, 5, 10]), (-134400, [1, 1, 1, 2, 6, 9]), (-134400, [1, 1, 1, 2, 7, 8])]

def node20Piece16Output_sector0_chunk1 : RawPoly ℕ := [(-2800, [1, 1, 1, 3, 3, 3, 4, 4]), (-134400, [1, 1, 1, 3, 4, 10]), (-86800, [1, 1, 1, 4, 4, 9]), (-134400, [1, 1, 1, 4, 5, 8]), (-134400, [1, 1, 1, 4, 6, 7]), (-268800, [1, 1, 1, 17]), (-12600, [1, 1, 2, 2, 2, 4, 4, 4]), (-12600, [1, 1, 2, 2, 3, 3, 4, 4]), (-201600, [1, 1, 2, 2, 4, 10]), (-201600, [1, 1, 2, 3, 4, 9]), (-182700, [1, 1, 2, 4, 4, 8]), (-201600, [1, 1, 2, 4, 5, 7]), (-100800, [1, 1, 2, 4, 6, 6]), (-403200, [1, 1, 2, 16]), (-50400, [1, 1, 3, 4, 4, 7]), (-50400, [1, 1, 4, 4, 4, 6]), (-25200, [1, 1, 4, 4, 5, 5]), (-403200, [1, 1, 4, 14]), (-25200, [1, 2, 2, 4, 4, 7]), (-25200, [1, 2, 3, 4, 4, 6]), (-25200, [1, 2, 4, 4, 4, 5]), (-201600, [1, 2, 4, 13]), (-50400, [1, 4, 4, 11]), (-8400, [2, 4, 4, 10])]

def node20Piece16Output_sector0 : RawPoly ℕ := [node20Piece16Output_sector0_chunk0, node20Piece16Output_sector0_chunk1].flatten

def node20Piece16Output : SectorVector := [(0, node20Piece16Output_sector0)]

def node20Piece16UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 2, 4, 4])]

def node20Piece16UnitInput_sector0 : RawPoly ℕ := [node20Piece16UnitInput_sector0_chunk0].flatten

def node20Piece16UnitInput : SectorVector := [(0, node20Piece16UnitInput_sector0)]

def node20Piece16UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 2, 4, 4, 4]), (12, [1, 1, 1, 1, 1, 2, 2, 3, 4, 4]), (96, [1, 1, 1, 1, 1, 2, 4, 9]), (24, [1, 1, 1, 1, 1, 4, 4, 7]), (4, [1, 1, 1, 1, 2, 2, 2, 2, 4, 4]), (192, [1, 1, 1, 1, 2, 2, 4, 8]), (192, [1, 1, 1, 1, 2, 3, 4, 7]), (256, [1, 1, 1, 1, 2, 4, 4, 6]), (96, [1, 1, 1, 1, 2, 4, 5, 5]), (384, [1, 1, 1, 1, 2, 14]), (48, [1, 1, 1, 1, 3, 4, 4, 5]), (24, [1, 1, 1, 1, 4, 4, 4, 4]), (384, [1, 1, 1, 1, 4, 12]), (96, [1, 1, 1, 2, 2, 2, 4, 7]), (192, [1, 1, 1, 2, 2, 3, 4, 6]), (288, [1, 1, 1, 2, 2, 4, 4, 5]), (384, [1, 1, 1, 2, 2, 13]), (96, [1, 1, 1, 2, 3, 3, 4, 5]), (226, [1, 1, 1, 2, 3, 4, 4, 4]), (384, [1, 1, 1, 2, 3, 12]), (-816, [1, 1, 1, 2, 4, 11]), (384, [1, 1, 1, 2, 5, 10]), (384, [1, 1, 1, 2, 6, 9]), (384, [1, 1, 1, 2, 7, 8])]

def node20Piece16UnitOutput_sector0_chunk1 : RawPoly ℕ := [(8, [1, 1, 1, 3, 3, 3, 4, 4]), (384, [1, 1, 1, 3, 4, 10]), (248, [1, 1, 1, 4, 4, 9]), (384, [1, 1, 1, 4, 5, 8]), (384, [1, 1, 1, 4, 6, 7]), (768, [1, 1, 1, 17]), (36, [1, 1, 2, 2, 2, 4, 4, 4]), (36, [1, 1, 2, 2, 3, 3, 4, 4]), (576, [1, 1, 2, 2, 4, 10]), (576, [1, 1, 2, 3, 4, 9]), (522, [1, 1, 2, 4, 4, 8]), (576, [1, 1, 2, 4, 5, 7]), (288, [1, 1, 2, 4, 6, 6]), (1152, [1, 1, 2, 16]), (144, [1, 1, 3, 4, 4, 7]), (144, [1, 1, 4, 4, 4, 6]), (72, [1, 1, 4, 4, 5, 5]), (1152, [1, 1, 4, 14]), (72, [1, 2, 2, 4, 4, 7]), (72, [1, 2, 3, 4, 4, 6]), (72, [1, 2, 4, 4, 4, 5]), (576, [1, 2, 4, 13]), (144, [1, 4, 4, 11]), (24, [2, 4, 4, 10])]

def node20Piece16UnitOutput_sector0 : RawPoly ℕ := [node20Piece16UnitOutput_sector0_chunk0, node20Piece16UnitOutput_sector0_chunk1].flatten

def node20Piece16UnitOutput : SectorVector := [(0, node20Piece16UnitOutput_sector0)]

theorem node20Piece16_check : VectorCertificate (neutralBoundS JR (-4) node20Piece16UnitInput) node20Piece16UnitOutput := by decide +kernel

theorem node20Piece16_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece16Input) = evaluate node20Piece16Output :=
  mode_of_scaled _ _ (-350) node20Piece16UnitInput node20Piece16UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece16_check)

def node20Piece17Input_sector0 : RawPoly ℕ := [(-1600/9, [1, 1, 1, 3, 3, 4])]

def node20Piece17Input : SectorVector := [(0, node20Piece17Input_sector0)]
def node20Piece17Output_sector0_chunk0 : RawPoly ℕ := [(-6400/9, [1, 1, 1, 1, 1, 1, 3, 3, 4, 4]), (-6400/3, [1, 1, 1, 1, 1, 2, 3, 3, 3, 4]), (-25600/3, [1, 1, 1, 1, 1, 3, 3, 9]), (-12800, [1, 1, 1, 1, 1, 3, 4, 8]), (-6400/9, [1, 1, 1, 1, 2, 2, 2, 3, 3, 4]), (-51200/3, [1, 1, 1, 1, 2, 3, 3, 8]), (-25600, [1, 1, 1, 1, 2, 3, 4, 7]), (-51200/3, [1, 1, 1, 1, 3, 3, 3, 7]), (-409600/9, [1, 1, 1, 1, 3, 3, 4, 6]), (-25600/3, [1, 1, 1, 1, 3, 3, 5, 5]), (-25600, [1, 1, 1, 1, 3, 4, 4, 5]), (-102400, [1, 1, 1, 1, 3, 13]), (-38400, [1, 1, 1, 1, 4, 12]), (-25600/3, [1, 1, 1, 2, 2, 3, 3, 7]), (-12800, [1, 1, 1, 2, 2, 3, 4, 6]), (-51200/3, [1, 1, 1, 2, 3, 3, 3, 6]), (-166400/3, [1, 1, 1, 2, 3, 3, 4, 5]), (-12800, [1, 1, 1, 2, 3, 4, 4, 4]), (-102400, [1, 1, 1, 2, 3, 12]), (-38400, [1, 1, 1, 2, 4, 11]), (-25600/3, [1, 1, 1, 3, 3, 3, 3, 5]), (-323200/9, [1, 1, 1, 3, 3, 3, 4, 4]), (38400, [1, 1, 1, 3, 3, 11]), (-12800/3, [1, 1, 1, 3, 4, 10])]

def node20Piece17Output_sector0_chunk1 : RawPoly ℕ := [(-102400, [1, 1, 1, 3, 5, 9]), (-102400, [1, 1, 1, 3, 6, 8]), (-51200, [1, 1, 1, 3, 7, 7]), (-38400, [1, 1, 1, 4, 4, 9]), (-38400, [1, 1, 1, 4, 5, 8]), (-38400, [1, 1, 1, 4, 6, 7]), (-153600, [1, 1, 1, 17]), (-6400, [1, 1, 2, 2, 3, 3, 4, 4]), (-6400, [1, 1, 2, 3, 3, 3, 3, 4]), (-51200, [1, 1, 2, 3, 3, 10]), (-76800, [1, 1, 2, 3, 4, 9]), (-51200, [1, 1, 3, 3, 3, 9]), (-92800, [1, 1, 3, 3, 4, 8]), (-51200, [1, 1, 3, 3, 5, 7]), (-25600, [1, 1, 3, 3, 6, 6]), (-76800, [1, 1, 3, 4, 4, 7]), (-76800, [1, 1, 3, 4, 5, 6]), (-307200, [1, 1, 3, 15]), (-115200, [1, 1, 4, 14]), (-12800, [1, 2, 3, 3, 4, 7]), (-12800, [1, 3, 3, 3, 4, 6]), (-12800, [1, 3, 3, 4, 4, 5]), (-51200, [1, 3, 3, 13]), (-76800, [1, 3, 4, 12])]

def node20Piece17Output_sector0_chunk2 : RawPoly ℕ := [(-12800/3, [3, 3, 4, 10])]

def node20Piece17Output_sector0 : RawPoly ℕ := [node20Piece17Output_sector0_chunk0, node20Piece17Output_sector0_chunk1, node20Piece17Output_sector0_chunk2].flatten

def node20Piece17Output : SectorVector := [(0, node20Piece17Output_sector0)]

def node20Piece17UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 3, 3, 4])]

def node20Piece17UnitInput_sector0 : RawPoly ℕ := [node20Piece17UnitInput_sector0_chunk0].flatten

def node20Piece17UnitInput : SectorVector := [(0, node20Piece17UnitInput_sector0)]

def node20Piece17UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 3, 3, 4, 4]), (12, [1, 1, 1, 1, 1, 2, 3, 3, 3, 4]), (48, [1, 1, 1, 1, 1, 3, 3, 9]), (72, [1, 1, 1, 1, 1, 3, 4, 8]), (4, [1, 1, 1, 1, 2, 2, 2, 3, 3, 4]), (96, [1, 1, 1, 1, 2, 3, 3, 8]), (144, [1, 1, 1, 1, 2, 3, 4, 7]), (96, [1, 1, 1, 1, 3, 3, 3, 7]), (256, [1, 1, 1, 1, 3, 3, 4, 6]), (48, [1, 1, 1, 1, 3, 3, 5, 5]), (144, [1, 1, 1, 1, 3, 4, 4, 5]), (576, [1, 1, 1, 1, 3, 13]), (216, [1, 1, 1, 1, 4, 12]), (48, [1, 1, 1, 2, 2, 3, 3, 7]), (72, [1, 1, 1, 2, 2, 3, 4, 6]), (96, [1, 1, 1, 2, 3, 3, 3, 6]), (312, [1, 1, 1, 2, 3, 3, 4, 5]), (72, [1, 1, 1, 2, 3, 4, 4, 4]), (576, [1, 1, 1, 2, 3, 12]), (216, [1, 1, 1, 2, 4, 11]), (48, [1, 1, 1, 3, 3, 3, 3, 5]), (202, [1, 1, 1, 3, 3, 3, 4, 4]), (-216, [1, 1, 1, 3, 3, 11]), (24, [1, 1, 1, 3, 4, 10])]

def node20Piece17UnitOutput_sector0_chunk1 : RawPoly ℕ := [(576, [1, 1, 1, 3, 5, 9]), (576, [1, 1, 1, 3, 6, 8]), (288, [1, 1, 1, 3, 7, 7]), (216, [1, 1, 1, 4, 4, 9]), (216, [1, 1, 1, 4, 5, 8]), (216, [1, 1, 1, 4, 6, 7]), (864, [1, 1, 1, 17]), (36, [1, 1, 2, 2, 3, 3, 4, 4]), (36, [1, 1, 2, 3, 3, 3, 3, 4]), (288, [1, 1, 2, 3, 3, 10]), (432, [1, 1, 2, 3, 4, 9]), (288, [1, 1, 3, 3, 3, 9]), (522, [1, 1, 3, 3, 4, 8]), (288, [1, 1, 3, 3, 5, 7]), (144, [1, 1, 3, 3, 6, 6]), (432, [1, 1, 3, 4, 4, 7]), (432, [1, 1, 3, 4, 5, 6]), (1728, [1, 1, 3, 15]), (648, [1, 1, 4, 14]), (72, [1, 2, 3, 3, 4, 7]), (72, [1, 3, 3, 3, 4, 6]), (72, [1, 3, 3, 4, 4, 5]), (288, [1, 3, 3, 13]), (432, [1, 3, 4, 12])]

def node20Piece17UnitOutput_sector0_chunk2 : RawPoly ℕ := [(24, [3, 3, 4, 10])]

def node20Piece17UnitOutput_sector0 : RawPoly ℕ := [node20Piece17UnitOutput_sector0_chunk0, node20Piece17UnitOutput_sector0_chunk1, node20Piece17UnitOutput_sector0_chunk2].flatten

def node20Piece17UnitOutput : SectorVector := [(0, node20Piece17UnitOutput_sector0)]

theorem node20Piece17_check : VectorCertificate (neutralBoundS JR (-4) node20Piece17UnitInput) node20Piece17UnitOutput := by decide +kernel

theorem node20Piece17_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece17Input) = evaluate node20Piece17Output :=
  mode_of_scaled _ _ (-1600/9) node20Piece17UnitInput node20Piece17UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece17_check)

def node20Piece18Input_sector0 : RawPoly ℕ := [(-96, [1, 1, 1, 10])]

def node20Piece18Input : SectorVector := [(0, node20Piece18Input_sector0)]
def node20Piece18Output_sector0_chunk0 : RawPoly ℕ := [(-384, [1, 1, 1, 1, 1, 1, 4, 10]), (-1152, [1, 1, 1, 1, 1, 2, 3, 10]), (-11520, [1, 1, 1, 1, 1, 15]), (-384, [1, 1, 1, 1, 2, 2, 2, 10]), (-23040, [1, 1, 1, 1, 2, 14]), (-23040, [1, 1, 1, 1, 3, 13]), (-23040, [1, 1, 1, 1, 4, 12]), (-23040, [1, 1, 1, 1, 5, 11]), (-24576, [1, 1, 1, 1, 6, 10]), (-23040, [1, 1, 1, 1, 7, 9]), (-11520, [1, 1, 1, 1, 8, 8]), (-11520, [1, 1, 1, 2, 2, 13]), (-23040, [1, 1, 1, 2, 3, 12]), (-23040, [1, 1, 1, 2, 4, 11]), (-29952, [1, 1, 1, 2, 5, 10]), (-23040, [1, 1, 1, 2, 6, 9]), (-23040, [1, 1, 1, 2, 7, 8]), (-11520, [1, 1, 1, 3, 3, 11]), (-30912, [1, 1, 1, 3, 4, 10]), (-23040, [1, 1, 1, 3, 5, 9]), (-23040, [1, 1, 1, 3, 6, 8]), (-11520, [1, 1, 1, 3, 7, 7]), (-11520, [1, 1, 1, 4, 4, 9]), (-23040, [1, 1, 1, 4, 5, 8])]

def node20Piece18Output_sector0_chunk1 : RawPoly ℕ := [(-23040, [1, 1, 1, 4, 6, 7]), (-11520, [1, 1, 1, 5, 5, 7]), (-11520, [1, 1, 1, 5, 6, 6]), (794880, [1, 1, 1, 17]), (-3456, [1, 1, 2, 2, 4, 10]), (-3456, [1, 1, 2, 3, 3, 10]), (-69120, [1, 1, 2, 16]), (-69120, [1, 1, 3, 15]), (-69120, [1, 1, 4, 14]), (-69120, [1, 1, 5, 13]), (-69120, [1, 1, 6, 12]), (-69120, [1, 1, 7, 11]), (-50112, [1, 1, 8, 10]), (-34560, [1, 1, 9, 9]), (-6912, [1, 2, 7, 10]), (-6912, [1, 3, 6, 10]), (-6912, [1, 4, 5, 10]), (-69120, [1, 19]), (-2304, [10, 10])]

def node20Piece18Output_sector0 : RawPoly ℕ := [node20Piece18Output_sector0_chunk0, node20Piece18Output_sector0_chunk1].flatten

def node20Piece18Output : SectorVector := [(0, node20Piece18Output_sector0)]

def node20Piece18UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 10])]

def node20Piece18UnitInput_sector0 : RawPoly ℕ := [node20Piece18UnitInput_sector0_chunk0].flatten

def node20Piece18UnitInput : SectorVector := [(0, node20Piece18UnitInput_sector0)]

def node20Piece18UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 4, 10]), (12, [1, 1, 1, 1, 1, 2, 3, 10]), (120, [1, 1, 1, 1, 1, 15]), (4, [1, 1, 1, 1, 2, 2, 2, 10]), (240, [1, 1, 1, 1, 2, 14]), (240, [1, 1, 1, 1, 3, 13]), (240, [1, 1, 1, 1, 4, 12]), (240, [1, 1, 1, 1, 5, 11]), (256, [1, 1, 1, 1, 6, 10]), (240, [1, 1, 1, 1, 7, 9]), (120, [1, 1, 1, 1, 8, 8]), (120, [1, 1, 1, 2, 2, 13]), (240, [1, 1, 1, 2, 3, 12]), (240, [1, 1, 1, 2, 4, 11]), (312, [1, 1, 1, 2, 5, 10]), (240, [1, 1, 1, 2, 6, 9]), (240, [1, 1, 1, 2, 7, 8]), (120, [1, 1, 1, 3, 3, 11]), (322, [1, 1, 1, 3, 4, 10]), (240, [1, 1, 1, 3, 5, 9]), (240, [1, 1, 1, 3, 6, 8]), (120, [1, 1, 1, 3, 7, 7]), (120, [1, 1, 1, 4, 4, 9]), (240, [1, 1, 1, 4, 5, 8])]

def node20Piece18UnitOutput_sector0_chunk1 : RawPoly ℕ := [(240, [1, 1, 1, 4, 6, 7]), (120, [1, 1, 1, 5, 5, 7]), (120, [1, 1, 1, 5, 6, 6]), (-8280, [1, 1, 1, 17]), (36, [1, 1, 2, 2, 4, 10]), (36, [1, 1, 2, 3, 3, 10]), (720, [1, 1, 2, 16]), (720, [1, 1, 3, 15]), (720, [1, 1, 4, 14]), (720, [1, 1, 5, 13]), (720, [1, 1, 6, 12]), (720, [1, 1, 7, 11]), (522, [1, 1, 8, 10]), (360, [1, 1, 9, 9]), (72, [1, 2, 7, 10]), (72, [1, 3, 6, 10]), (72, [1, 4, 5, 10]), (720, [1, 19]), (24, [10, 10])]

def node20Piece18UnitOutput_sector0 : RawPoly ℕ := [node20Piece18UnitOutput_sector0_chunk0, node20Piece18UnitOutput_sector0_chunk1].flatten

def node20Piece18UnitOutput : SectorVector := [(0, node20Piece18UnitOutput_sector0)]

theorem node20Piece18_check : VectorCertificate (neutralBoundS JR (-4) node20Piece18UnitInput) node20Piece18UnitOutput := by decide +kernel

theorem node20Piece18_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece18Input) = evaluate node20Piece18Output :=
  mode_of_scaled _ _ (-96) node20Piece18UnitInput node20Piece18UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece18_check)

def node20Piece19Input_sector0 : RawPoly ℕ := [(-32, [1, 1, 2, 2, 2, 5])]

def node20Piece19Input : SectorVector := [(0, node20Piece19Input_sector0)]
def node20Piece19Output_sector0_chunk0 : RawPoly ℕ := [(-128, [1, 1, 1, 1, 1, 2, 2, 2, 4, 5]), (-384, [1, 1, 1, 1, 2, 2, 2, 2, 3, 5]), (-1920, [1, 1, 1, 1, 2, 2, 2, 10]), (-2304, [1, 1, 1, 1, 2, 2, 5, 7]), (-128, [1, 1, 1, 2, 2, 2, 2, 2, 2, 5]), (-3840, [1, 1, 1, 2, 2, 2, 2, 9]), (-3840, [1, 1, 1, 2, 2, 2, 3, 8]), (-3840, [1, 1, 1, 2, 2, 2, 4, 7]), (-8576, [1, 1, 1, 2, 2, 2, 5, 6]), (-4608, [1, 1, 1, 2, 2, 3, 5, 5]), (-2304, [1, 1, 1, 2, 2, 4, 4, 5]), (-23040, [1, 1, 1, 2, 2, 13]), (-9216, [1, 1, 1, 2, 5, 10]), (-1920, [1, 1, 2, 2, 2, 2, 2, 8]), (-3840, [1, 1, 2, 2, 2, 2, 3, 7]), (-3840, [1, 1, 2, 2, 2, 2, 4, 6]), (-5760, [1, 1, 2, 2, 2, 2, 5, 5]), (-1920, [1, 1, 2, 2, 2, 3, 3, 6]), (-10304, [1, 1, 2, 2, 2, 3, 4, 5]), (-640, [1, 1, 2, 2, 2, 4, 4, 4]), (25280, [1, 1, 2, 2, 2, 12]), (-768, [1, 1, 2, 2, 3, 3, 3, 5]), (-23040, [1, 1, 2, 2, 3, 11]), (-23040, [1, 1, 2, 2, 4, 10])]

def node20Piece19Output_sector0_chunk1 : RawPoly ℕ := [(-14592, [1, 1, 2, 2, 5, 9]), (-23040, [1, 1, 2, 2, 6, 8]), (-11520, [1, 1, 2, 2, 7, 7]), (-9216, [1, 1, 2, 3, 5, 8]), (-9216, [1, 1, 2, 4, 5, 7]), (-9216, [1, 1, 2, 5, 5, 6]), (-46080, [1, 1, 2, 16]), (-6144, [1, 1, 5, 13]), (-768, [1, 2, 2, 2, 2, 2, 4, 5]), (-768, [1, 2, 2, 2, 2, 3, 3, 5]), (-7680, [1, 2, 2, 2, 2, 11]), (-7680, [1, 2, 2, 2, 3, 10]), (-7680, [1, 2, 2, 2, 4, 9]), (-11904, [1, 2, 2, 2, 5, 8]), (-7680, [1, 2, 2, 2, 6, 7]), (-9216, [1, 2, 2, 3, 5, 7]), (-9216, [1, 2, 2, 4, 5, 6]), (-4608, [1, 2, 2, 5, 5, 5]), (-46080, [1, 2, 2, 15]), (-18432, [1, 2, 5, 12]), (-768, [2, 2, 2, 2, 5, 7]), (-768, [2, 2, 2, 3, 5, 6]), (-768, [2, 2, 2, 4, 5, 5]), (-3840, [2, 2, 2, 14])]

def node20Piece19Output_sector0_chunk2 : RawPoly ℕ := [(-4608, [2, 2, 5, 11])]

def node20Piece19Output_sector0 : RawPoly ℕ := [node20Piece19Output_sector0_chunk0, node20Piece19Output_sector0_chunk1, node20Piece19Output_sector0_chunk2].flatten

def node20Piece19Output : SectorVector := [(0, node20Piece19Output_sector0)]

def node20Piece19UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 2, 2, 2, 5])]

def node20Piece19UnitInput_sector0 : RawPoly ℕ := [node20Piece19UnitInput_sector0_chunk0].flatten

def node20Piece19UnitInput : SectorVector := [(0, node20Piece19UnitInput_sector0)]

def node20Piece19UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 2, 2, 2, 4, 5]), (12, [1, 1, 1, 1, 2, 2, 2, 2, 3, 5]), (60, [1, 1, 1, 1, 2, 2, 2, 10]), (72, [1, 1, 1, 1, 2, 2, 5, 7]), (4, [1, 1, 1, 2, 2, 2, 2, 2, 2, 5]), (120, [1, 1, 1, 2, 2, 2, 2, 9]), (120, [1, 1, 1, 2, 2, 2, 3, 8]), (120, [1, 1, 1, 2, 2, 2, 4, 7]), (268, [1, 1, 1, 2, 2, 2, 5, 6]), (144, [1, 1, 1, 2, 2, 3, 5, 5]), (72, [1, 1, 1, 2, 2, 4, 4, 5]), (720, [1, 1, 1, 2, 2, 13]), (288, [1, 1, 1, 2, 5, 10]), (60, [1, 1, 2, 2, 2, 2, 2, 8]), (120, [1, 1, 2, 2, 2, 2, 3, 7]), (120, [1, 1, 2, 2, 2, 2, 4, 6]), (180, [1, 1, 2, 2, 2, 2, 5, 5]), (60, [1, 1, 2, 2, 2, 3, 3, 6]), (322, [1, 1, 2, 2, 2, 3, 4, 5]), (20, [1, 1, 2, 2, 2, 4, 4, 4]), (-790, [1, 1, 2, 2, 2, 12]), (24, [1, 1, 2, 2, 3, 3, 3, 5]), (720, [1, 1, 2, 2, 3, 11]), (720, [1, 1, 2, 2, 4, 10])]

def node20Piece19UnitOutput_sector0_chunk1 : RawPoly ℕ := [(456, [1, 1, 2, 2, 5, 9]), (720, [1, 1, 2, 2, 6, 8]), (360, [1, 1, 2, 2, 7, 7]), (288, [1, 1, 2, 3, 5, 8]), (288, [1, 1, 2, 4, 5, 7]), (288, [1, 1, 2, 5, 5, 6]), (1440, [1, 1, 2, 16]), (192, [1, 1, 5, 13]), (24, [1, 2, 2, 2, 2, 2, 4, 5]), (24, [1, 2, 2, 2, 2, 3, 3, 5]), (240, [1, 2, 2, 2, 2, 11]), (240, [1, 2, 2, 2, 3, 10]), (240, [1, 2, 2, 2, 4, 9]), (372, [1, 2, 2, 2, 5, 8]), (240, [1, 2, 2, 2, 6, 7]), (288, [1, 2, 2, 3, 5, 7]), (288, [1, 2, 2, 4, 5, 6]), (144, [1, 2, 2, 5, 5, 5]), (1440, [1, 2, 2, 15]), (576, [1, 2, 5, 12]), (24, [2, 2, 2, 2, 5, 7]), (24, [2, 2, 2, 3, 5, 6]), (24, [2, 2, 2, 4, 5, 5]), (120, [2, 2, 2, 14])]

def node20Piece19UnitOutput_sector0_chunk2 : RawPoly ℕ := [(144, [2, 2, 5, 11])]

def node20Piece19UnitOutput_sector0 : RawPoly ℕ := [node20Piece19UnitOutput_sector0_chunk0, node20Piece19UnitOutput_sector0_chunk1, node20Piece19UnitOutput_sector0_chunk2].flatten

def node20Piece19UnitOutput : SectorVector := [(0, node20Piece19UnitOutput_sector0)]

theorem node20Piece19_check : VectorCertificate (neutralBoundS JR (-4) node20Piece19UnitInput) node20Piece19UnitOutput := by decide +kernel

theorem node20Piece19_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece19Input) = evaluate node20Piece19Output :=
  mode_of_scaled _ _ (-32) node20Piece19UnitInput node20Piece19UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece19_check)

def node20Piece20Input_sector0 : RawPoly ℕ := [(120, [1, 1, 2, 2, 3, 4])]

def node20Piece20Input : SectorVector := [(0, node20Piece20Input_sector0)]
def node20Piece20Output_sector0_chunk0 : RawPoly ℕ := [(480, [1, 1, 1, 1, 1, 2, 2, 3, 4, 4]), (1440, [1, 1, 1, 1, 2, 2, 2, 3, 3, 4]), (5760, [1, 1, 1, 1, 2, 2, 3, 9]), (4320, [1, 1, 1, 1, 2, 2, 4, 8]), (5760, [1, 1, 1, 1, 2, 3, 4, 7]), (480, [1, 1, 1, 2, 2, 2, 2, 2, 3, 4]), (11520, [1, 1, 1, 2, 2, 2, 3, 8]), (8640, [1, 1, 1, 2, 2, 2, 4, 7]), (11520, [1, 1, 1, 2, 2, 3, 3, 7]), (32160, [1, 1, 1, 2, 2, 3, 4, 6]), (5760, [1, 1, 1, 2, 2, 3, 5, 5]), (8640, [1, 1, 1, 2, 2, 4, 4, 5]), (34560, [1, 1, 1, 2, 2, 13]), (11520, [1, 1, 1, 2, 3, 3, 4, 5]), (5760, [1, 1, 1, 2, 3, 4, 4, 4]), (46080, [1, 1, 1, 2, 3, 12]), (34560, [1, 1, 1, 2, 4, 11]), (11520, [1, 1, 1, 3, 4, 10]), (5760, [1, 1, 2, 2, 2, 2, 3, 7]), (4320, [1, 1, 2, 2, 2, 2, 4, 6]), (11520, [1, 1, 2, 2, 2, 3, 3, 6]), (31680, [1, 1, 2, 2, 2, 3, 4, 5]), (4320, [1, 1, 2, 2, 2, 4, 4, 4]), (34560, [1, 1, 2, 2, 2, 12])]

def node20Piece20Output_sector0_chunk1 : RawPoly ℕ := [(5760, [1, 1, 2, 2, 3, 3, 3, 5]), (28560, [1, 1, 2, 2, 3, 3, 4, 4]), (-25920, [1, 1, 2, 2, 3, 11]), (14400, [1, 1, 2, 2, 4, 10]), (34560, [1, 1, 2, 2, 5, 9]), (34560, [1, 1, 2, 2, 6, 8]), (17280, [1, 1, 2, 2, 7, 7]), (1920, [1, 1, 2, 3, 3, 3, 3, 4]), (46080, [1, 1, 2, 3, 3, 10]), (48000, [1, 1, 2, 3, 4, 9]), (46080, [1, 1, 2, 3, 5, 8]), (46080, [1, 1, 2, 3, 6, 7]), (34560, [1, 1, 2, 4, 4, 8]), (34560, [1, 1, 2, 4, 5, 7]), (17280, [1, 1, 2, 4, 6, 6]), (138240, [1, 1, 2, 16]), (11520, [1, 1, 3, 3, 4, 8]), (11520, [1, 1, 3, 4, 4, 7]), (11520, [1, 1, 3, 4, 5, 6]), (46080, [1, 1, 3, 15]), (34560, [1, 1, 4, 14]), (2880, [1, 2, 2, 2, 2, 3, 4, 4]), (2880, [1, 2, 2, 2, 3, 3, 3, 4]), (23040, [1, 2, 2, 2, 3, 10])]

def node20Piece20Output_sector0_chunk2 : RawPoly ℕ := [(17280, [1, 2, 2, 2, 4, 9]), (23040, [1, 2, 2, 3, 3, 9]), (44640, [1, 2, 2, 3, 4, 8]), (23040, [1, 2, 2, 3, 5, 7]), (11520, [1, 2, 2, 3, 6, 6]), (17280, [1, 2, 2, 4, 4, 7]), (17280, [1, 2, 2, 4, 5, 6]), (69120, [1, 2, 2, 15]), (23040, [1, 2, 3, 3, 4, 7]), (23040, [1, 2, 3, 4, 4, 6]), (11520, [1, 2, 3, 4, 5, 5]), (92160, [1, 2, 3, 14]), (69120, [1, 2, 4, 13]), (23040, [1, 3, 4, 12]), (2880, [2, 2, 2, 3, 4, 7]), (2880, [2, 2, 3, 3, 4, 6]), (2880, [2, 2, 3, 4, 4, 5]), (11520, [2, 2, 3, 13]), (8640, [2, 2, 4, 12]), (11520, [2, 3, 4, 11])]

def node20Piece20Output_sector0 : RawPoly ℕ := [node20Piece20Output_sector0_chunk0, node20Piece20Output_sector0_chunk1, node20Piece20Output_sector0_chunk2].flatten

def node20Piece20Output : SectorVector := [(0, node20Piece20Output_sector0)]

def node20Piece20UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 2, 2, 3, 4])]

def node20Piece20UnitInput_sector0 : RawPoly ℕ := [node20Piece20UnitInput_sector0_chunk0].flatten

def node20Piece20UnitInput : SectorVector := [(0, node20Piece20UnitInput_sector0)]

def node20Piece20UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 2, 2, 3, 4, 4]), (12, [1, 1, 1, 1, 2, 2, 2, 3, 3, 4]), (48, [1, 1, 1, 1, 2, 2, 3, 9]), (36, [1, 1, 1, 1, 2, 2, 4, 8]), (48, [1, 1, 1, 1, 2, 3, 4, 7]), (4, [1, 1, 1, 2, 2, 2, 2, 2, 3, 4]), (96, [1, 1, 1, 2, 2, 2, 3, 8]), (72, [1, 1, 1, 2, 2, 2, 4, 7]), (96, [1, 1, 1, 2, 2, 3, 3, 7]), (268, [1, 1, 1, 2, 2, 3, 4, 6]), (48, [1, 1, 1, 2, 2, 3, 5, 5]), (72, [1, 1, 1, 2, 2, 4, 4, 5]), (288, [1, 1, 1, 2, 2, 13]), (96, [1, 1, 1, 2, 3, 3, 4, 5]), (48, [1, 1, 1, 2, 3, 4, 4, 4]), (384, [1, 1, 1, 2, 3, 12]), (288, [1, 1, 1, 2, 4, 11]), (96, [1, 1, 1, 3, 4, 10]), (48, [1, 1, 2, 2, 2, 2, 3, 7]), (36, [1, 1, 2, 2, 2, 2, 4, 6]), (96, [1, 1, 2, 2, 2, 3, 3, 6]), (264, [1, 1, 2, 2, 2, 3, 4, 5]), (36, [1, 1, 2, 2, 2, 4, 4, 4]), (288, [1, 1, 2, 2, 2, 12])]

def node20Piece20UnitOutput_sector0_chunk1 : RawPoly ℕ := [(48, [1, 1, 2, 2, 3, 3, 3, 5]), (238, [1, 1, 2, 2, 3, 3, 4, 4]), (-216, [1, 1, 2, 2, 3, 11]), (120, [1, 1, 2, 2, 4, 10]), (288, [1, 1, 2, 2, 5, 9]), (288, [1, 1, 2, 2, 6, 8]), (144, [1, 1, 2, 2, 7, 7]), (16, [1, 1, 2, 3, 3, 3, 3, 4]), (384, [1, 1, 2, 3, 3, 10]), (400, [1, 1, 2, 3, 4, 9]), (384, [1, 1, 2, 3, 5, 8]), (384, [1, 1, 2, 3, 6, 7]), (288, [1, 1, 2, 4, 4, 8]), (288, [1, 1, 2, 4, 5, 7]), (144, [1, 1, 2, 4, 6, 6]), (1152, [1, 1, 2, 16]), (96, [1, 1, 3, 3, 4, 8]), (96, [1, 1, 3, 4, 4, 7]), (96, [1, 1, 3, 4, 5, 6]), (384, [1, 1, 3, 15]), (288, [1, 1, 4, 14]), (24, [1, 2, 2, 2, 2, 3, 4, 4]), (24, [1, 2, 2, 2, 3, 3, 3, 4]), (192, [1, 2, 2, 2, 3, 10])]

def node20Piece20UnitOutput_sector0_chunk2 : RawPoly ℕ := [(144, [1, 2, 2, 2, 4, 9]), (192, [1, 2, 2, 3, 3, 9]), (372, [1, 2, 2, 3, 4, 8]), (192, [1, 2, 2, 3, 5, 7]), (96, [1, 2, 2, 3, 6, 6]), (144, [1, 2, 2, 4, 4, 7]), (144, [1, 2, 2, 4, 5, 6]), (576, [1, 2, 2, 15]), (192, [1, 2, 3, 3, 4, 7]), (192, [1, 2, 3, 4, 4, 6]), (96, [1, 2, 3, 4, 5, 5]), (768, [1, 2, 3, 14]), (576, [1, 2, 4, 13]), (192, [1, 3, 4, 12]), (24, [2, 2, 2, 3, 4, 7]), (24, [2, 2, 3, 3, 4, 6]), (24, [2, 2, 3, 4, 4, 5]), (96, [2, 2, 3, 13]), (72, [2, 2, 4, 12]), (96, [2, 3, 4, 11])]

def node20Piece20UnitOutput_sector0 : RawPoly ℕ := [node20Piece20UnitOutput_sector0_chunk0, node20Piece20UnitOutput_sector0_chunk1, node20Piece20UnitOutput_sector0_chunk2].flatten

def node20Piece20UnitOutput : SectorVector := [(0, node20Piece20UnitOutput_sector0)]

theorem node20Piece20_check : VectorCertificate (neutralBoundS JR (-4) node20Piece20UnitInput) node20Piece20UnitOutput := by decide +kernel

theorem node20Piece20_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece20Input) = evaluate node20Piece20Output :=
  mode_of_scaled _ _ (120) node20Piece20UnitInput node20Piece20UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece20_check)

def node20Piece21Input_sector0 : RawPoly ℕ := [(11840/27, [1, 1, 2, 3, 3, 3])]

def node20Piece21Input : SectorVector := [(0, node20Piece21Input_sector0)]
def node20Piece21Output_sector0_chunk0 : RawPoly ℕ := [(47360/27, [1, 1, 1, 1, 1, 2, 3, 3, 3, 4]), (47360/9, [1, 1, 1, 1, 2, 2, 3, 3, 3, 3]), (47360, [1, 1, 1, 1, 2, 3, 3, 8]), (94720/9, [1, 1, 1, 1, 3, 3, 3, 7]), (47360/27, [1, 1, 1, 2, 2, 2, 2, 3, 3, 3]), (94720, [1, 1, 1, 2, 2, 3, 3, 7]), (3173120/27, [1, 1, 1, 2, 3, 3, 3, 6]), (94720, [1, 1, 1, 2, 3, 3, 4, 5]), (284160, [1, 1, 1, 2, 3, 12]), (189440/9, [1, 1, 1, 3, 3, 3, 3, 5]), (94720/9, [1, 1, 1, 3, 3, 3, 4, 4]), (189440, [1, 1, 1, 3, 3, 11]), (47360, [1, 1, 2, 2, 2, 3, 3, 6]), (378880/3, [1, 1, 2, 2, 3, 3, 3, 5]), (47360, [1, 1, 2, 2, 3, 3, 4, 4]), (284160, [1, 1, 2, 2, 3, 11]), (2533760/27, [1, 1, 2, 3, 3, 3, 3, 4]), (-378880/3, [1, 1, 2, 3, 3, 10]), (284160, [1, 1, 2, 3, 4, 9]), (284160, [1, 1, 2, 3, 5, 8]), (284160, [1, 1, 2, 3, 6, 7]), (284160, [1, 1, 2, 16]), (94720/27, [1, 1, 3, 3, 3, 3, 3, 3]), (2936320/27, [1, 1, 3, 3, 3, 9])]

def node20Piece21Output_sector0_chunk1 : RawPoly ℕ := [(189440, [1, 1, 3, 3, 4, 8]), (189440, [1, 1, 3, 3, 5, 7]), (94720, [1, 1, 3, 3, 6, 6]), (568320, [1, 1, 3, 15]), (94720/9, [1, 2, 2, 2, 3, 3, 3, 4]), (94720/9, [1, 2, 2, 3, 3, 3, 3, 3]), (189440, [1, 2, 2, 3, 3, 9]), (1468160/9, [1, 2, 3, 3, 3, 8]), (189440, [1, 2, 3, 3, 4, 7]), (189440, [1, 2, 3, 3, 5, 6]), (568320, [1, 2, 3, 14]), (378880/9, [1, 3, 3, 3, 3, 7]), (378880/9, [1, 3, 3, 3, 4, 6]), (189440/9, [1, 3, 3, 3, 5, 5]), (378880, [1, 3, 3, 13]), (94720/9, [2, 2, 3, 3, 3, 7]), (94720/9, [2, 3, 3, 3, 3, 6]), (94720/9, [2, 3, 3, 3, 4, 5]), (94720, [2, 3, 3, 12]), (189440/9, [3, 3, 3, 11])]

def node20Piece21Output_sector0 : RawPoly ℕ := [node20Piece21Output_sector0_chunk0, node20Piece21Output_sector0_chunk1].flatten

def node20Piece21Output : SectorVector := [(0, node20Piece21Output_sector0)]

def node20Piece21UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 2, 3, 3, 3])]

def node20Piece21UnitInput_sector0 : RawPoly ℕ := [node20Piece21UnitInput_sector0_chunk0].flatten

def node20Piece21UnitInput : SectorVector := [(0, node20Piece21UnitInput_sector0)]

def node20Piece21UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 2, 3, 3, 3, 4]), (12, [1, 1, 1, 1, 2, 2, 3, 3, 3, 3]), (108, [1, 1, 1, 1, 2, 3, 3, 8]), (24, [1, 1, 1, 1, 3, 3, 3, 7]), (4, [1, 1, 1, 2, 2, 2, 2, 3, 3, 3]), (216, [1, 1, 1, 2, 2, 3, 3, 7]), (268, [1, 1, 1, 2, 3, 3, 3, 6]), (216, [1, 1, 1, 2, 3, 3, 4, 5]), (648, [1, 1, 1, 2, 3, 12]), (48, [1, 1, 1, 3, 3, 3, 3, 5]), (24, [1, 1, 1, 3, 3, 3, 4, 4]), (432, [1, 1, 1, 3, 3, 11]), (108, [1, 1, 2, 2, 2, 3, 3, 6]), (288, [1, 1, 2, 2, 3, 3, 3, 5]), (108, [1, 1, 2, 2, 3, 3, 4, 4]), (648, [1, 1, 2, 2, 3, 11]), (214, [1, 1, 2, 3, 3, 3, 3, 4]), (-288, [1, 1, 2, 3, 3, 10]), (648, [1, 1, 2, 3, 4, 9]), (648, [1, 1, 2, 3, 5, 8]), (648, [1, 1, 2, 3, 6, 7]), (648, [1, 1, 2, 16]), (8, [1, 1, 3, 3, 3, 3, 3, 3]), (248, [1, 1, 3, 3, 3, 9])]

def node20Piece21UnitOutput_sector0_chunk1 : RawPoly ℕ := [(432, [1, 1, 3, 3, 4, 8]), (432, [1, 1, 3, 3, 5, 7]), (216, [1, 1, 3, 3, 6, 6]), (1296, [1, 1, 3, 15]), (24, [1, 2, 2, 2, 3, 3, 3, 4]), (24, [1, 2, 2, 3, 3, 3, 3, 3]), (432, [1, 2, 2, 3, 3, 9]), (372, [1, 2, 3, 3, 3, 8]), (432, [1, 2, 3, 3, 4, 7]), (432, [1, 2, 3, 3, 5, 6]), (1296, [1, 2, 3, 14]), (96, [1, 3, 3, 3, 3, 7]), (96, [1, 3, 3, 3, 4, 6]), (48, [1, 3, 3, 3, 5, 5]), (864, [1, 3, 3, 13]), (24, [2, 2, 3, 3, 3, 7]), (24, [2, 3, 3, 3, 3, 6]), (24, [2, 3, 3, 3, 4, 5]), (216, [2, 3, 3, 12]), (48, [3, 3, 3, 11])]

def node20Piece21UnitOutput_sector0 : RawPoly ℕ := [node20Piece21UnitOutput_sector0_chunk0, node20Piece21UnitOutput_sector0_chunk1].flatten

def node20Piece21UnitOutput : SectorVector := [(0, node20Piece21UnitOutput_sector0)]

theorem node20Piece21_check : VectorCertificate (neutralBoundS JR (-4) node20Piece21UnitInput) node20Piece21UnitOutput := by decide +kernel

theorem node20Piece21_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece21Input) = evaluate node20Piece21Output :=
  mode_of_scaled _ _ (11840/27) node20Piece21UnitInput node20Piece21UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece21_check)

def node20Piece22Input_sector0 : RawPoly ℕ := [(320/3, [1, 1, 2, 9])]

def node20Piece22Input : SectorVector := [(0, node20Piece22Input_sector0)]
def node20Piece22Output_sector0_chunk0 : RawPoly ℕ := [(1280/3, [1, 1, 1, 1, 1, 2, 4, 9]), (1280, [1, 1, 1, 1, 2, 2, 3, 9]), (11520, [1, 1, 1, 1, 2, 14]), (2560, [1, 1, 1, 1, 7, 9]), (1280/3, [1, 1, 1, 2, 2, 2, 2, 9]), (23040, [1, 1, 1, 2, 2, 13]), (23040, [1, 1, 1, 2, 3, 12]), (23040, [1, 1, 1, 2, 4, 11]), (23040, [1, 1, 1, 2, 5, 10]), (85760/3, [1, 1, 1, 2, 6, 9]), (23040, [1, 1, 1, 2, 7, 8]), (5120, [1, 1, 1, 3, 5, 9]), (2560, [1, 1, 1, 4, 4, 9]), (46080, [1, 1, 1, 17]), (11520, [1, 1, 2, 2, 2, 12]), (23040, [1, 1, 2, 2, 3, 11]), (23040, [1, 1, 2, 2, 4, 10]), (30720, [1, 1, 2, 2, 5, 9]), (23040, [1, 1, 2, 2, 6, 8]), (11520, [1, 1, 2, 2, 7, 7]), (11520, [1, 1, 2, 3, 3, 10]), (103040/3, [1, 1, 2, 3, 4, 9]), (23040, [1, 1, 2, 3, 5, 8]), (23040, [1, 1, 2, 3, 6, 7])]

def node20Piece22Output_sector0_chunk1 : RawPoly ℕ := [(11520, [1, 1, 2, 4, 4, 8]), (23040, [1, 1, 2, 4, 5, 7]), (11520, [1, 1, 2, 4, 6, 6]), (11520, [1, 1, 2, 5, 5, 6]), (-647040, [1, 1, 2, 16]), (2560/3, [1, 1, 3, 3, 3, 9]), (46080, [1, 1, 3, 15]), (46080, [1, 1, 4, 14]), (46080, [1, 1, 5, 13]), (46080, [1, 1, 6, 12]), (46080, [1, 1, 7, 11]), (46080, [1, 1, 8, 10]), (10240/3, [1, 1, 9, 9]), (2560, [1, 2, 2, 2, 4, 9]), (2560, [1, 2, 2, 3, 3, 9]), (46080, [1, 2, 2, 15]), (46080, [1, 2, 3, 14]), (46080, [1, 2, 4, 13]), (46080, [1, 2, 5, 12]), (46080, [1, 2, 6, 11]), (46080, [1, 2, 7, 10]), (39680, [1, 2, 8, 9]), (10240, [1, 3, 7, 9]), (10240, [1, 4, 6, 9])]

def node20Piece22Output_sector0_chunk2 : RawPoly ℕ := [(5120, [1, 5, 5, 9]), (92160, [1, 19]), (2560, [2, 2, 7, 9]), (2560, [2, 3, 6, 9]), (2560, [2, 4, 5, 9]), (23040, [2, 18]), (5120, [9, 11])]

def node20Piece22Output_sector0 : RawPoly ℕ := [node20Piece22Output_sector0_chunk0, node20Piece22Output_sector0_chunk1, node20Piece22Output_sector0_chunk2].flatten

def node20Piece22Output : SectorVector := [(0, node20Piece22Output_sector0)]

def node20Piece22UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 2, 9])]

def node20Piece22UnitInput_sector0 : RawPoly ℕ := [node20Piece22UnitInput_sector0_chunk0].flatten

def node20Piece22UnitInput : SectorVector := [(0, node20Piece22UnitInput_sector0)]

def node20Piece22UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 2, 4, 9]), (12, [1, 1, 1, 1, 2, 2, 3, 9]), (108, [1, 1, 1, 1, 2, 14]), (24, [1, 1, 1, 1, 7, 9]), (4, [1, 1, 1, 2, 2, 2, 2, 9]), (216, [1, 1, 1, 2, 2, 13]), (216, [1, 1, 1, 2, 3, 12]), (216, [1, 1, 1, 2, 4, 11]), (216, [1, 1, 1, 2, 5, 10]), (268, [1, 1, 1, 2, 6, 9]), (216, [1, 1, 1, 2, 7, 8]), (48, [1, 1, 1, 3, 5, 9]), (24, [1, 1, 1, 4, 4, 9]), (432, [1, 1, 1, 17]), (108, [1, 1, 2, 2, 2, 12]), (216, [1, 1, 2, 2, 3, 11]), (216, [1, 1, 2, 2, 4, 10]), (288, [1, 1, 2, 2, 5, 9]), (216, [1, 1, 2, 2, 6, 8]), (108, [1, 1, 2, 2, 7, 7]), (108, [1, 1, 2, 3, 3, 10]), (322, [1, 1, 2, 3, 4, 9]), (216, [1, 1, 2, 3, 5, 8]), (216, [1, 1, 2, 3, 6, 7])]

def node20Piece22UnitOutput_sector0_chunk1 : RawPoly ℕ := [(108, [1, 1, 2, 4, 4, 8]), (216, [1, 1, 2, 4, 5, 7]), (108, [1, 1, 2, 4, 6, 6]), (108, [1, 1, 2, 5, 5, 6]), (-6066, [1, 1, 2, 16]), (8, [1, 1, 3, 3, 3, 9]), (432, [1, 1, 3, 15]), (432, [1, 1, 4, 14]), (432, [1, 1, 5, 13]), (432, [1, 1, 6, 12]), (432, [1, 1, 7, 11]), (432, [1, 1, 8, 10]), (32, [1, 1, 9, 9]), (24, [1, 2, 2, 2, 4, 9]), (24, [1, 2, 2, 3, 3, 9]), (432, [1, 2, 2, 15]), (432, [1, 2, 3, 14]), (432, [1, 2, 4, 13]), (432, [1, 2, 5, 12]), (432, [1, 2, 6, 11]), (432, [1, 2, 7, 10]), (372, [1, 2, 8, 9]), (96, [1, 3, 7, 9]), (96, [1, 4, 6, 9])]

def node20Piece22UnitOutput_sector0_chunk2 : RawPoly ℕ := [(48, [1, 5, 5, 9]), (864, [1, 19]), (24, [2, 2, 7, 9]), (24, [2, 3, 6, 9]), (24, [2, 4, 5, 9]), (216, [2, 18]), (48, [9, 11])]

def node20Piece22UnitOutput_sector0 : RawPoly ℕ := [node20Piece22UnitOutput_sector0_chunk0, node20Piece22UnitOutput_sector0_chunk1, node20Piece22UnitOutput_sector0_chunk2].flatten

def node20Piece22UnitOutput : SectorVector := [(0, node20Piece22UnitOutput_sector0)]

theorem node20Piece22_check : VectorCertificate (neutralBoundS JR (-4) node20Piece22UnitInput) node20Piece22UnitOutput := by decide +kernel

theorem node20Piece22_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece22Input) = evaluate node20Piece22Output :=
  mode_of_scaled _ _ (320/3) node20Piece22UnitInput node20Piece22UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece22_check)

def node20Piece23Input_sector0 : RawPoly ℕ := [(180, [1, 1, 3, 8])]

def node20Piece23Input : SectorVector := [(0, node20Piece23Input_sector0)]
def node20Piece23Output_sector0_chunk0 : RawPoly ℕ := [(720, [1, 1, 1, 1, 1, 3, 4, 8]), (2160, [1, 1, 1, 1, 2, 3, 3, 8]), (17280, [1, 1, 1, 1, 3, 13]), (6480, [1, 1, 1, 1, 8, 8]), (720, [1, 1, 1, 2, 2, 2, 3, 8]), (34560, [1, 1, 1, 2, 3, 12]), (12960, [1, 1, 1, 2, 7, 8]), (34560, [1, 1, 1, 3, 3, 11]), (34560, [1, 1, 1, 3, 4, 10]), (34560, [1, 1, 1, 3, 5, 9]), (48240, [1, 1, 1, 3, 6, 8]), (17280, [1, 1, 1, 3, 7, 7]), (12960, [1, 1, 1, 4, 5, 8]), (103680, [1, 1, 1, 17]), (17280, [1, 1, 2, 2, 3, 11]), (6480, [1, 1, 2, 2, 6, 8]), (34560, [1, 1, 2, 3, 3, 10]), (34560, [1, 1, 2, 3, 4, 9]), (56160, [1, 1, 2, 3, 5, 8]), (34560, [1, 1, 2, 3, 6, 7]), (6480, [1, 1, 2, 4, 4, 8]), (103680, [1, 1, 2, 16]), (17280, [1, 1, 3, 3, 3, 9]), (51480, [1, 1, 3, 3, 4, 8])]

def node20Piece23Output_sector0_chunk1 : RawPoly ℕ := [(34560, [1, 1, 3, 3, 5, 7]), (17280, [1, 1, 3, 3, 6, 6]), (17280, [1, 1, 3, 4, 4, 7]), (34560, [1, 1, 3, 4, 5, 6]), (5760, [1, 1, 3, 5, 5, 5]), (-763200, [1, 1, 3, 15]), (103680, [1, 1, 4, 14]), (103680, [1, 1, 5, 13]), (103680, [1, 1, 6, 12]), (103680, [1, 1, 7, 11]), (21600, [1, 1, 8, 10]), (51840, [1, 1, 9, 9]), (4320, [1, 2, 2, 3, 4, 8]), (4320, [1, 2, 3, 3, 3, 8]), (69120, [1, 2, 3, 14]), (25920, [1, 2, 8, 9]), (69120, [1, 3, 3, 13]), (69120, [1, 3, 4, 12]), (69120, [1, 3, 5, 11]), (69120, [1, 3, 6, 10]), (69120, [1, 3, 7, 9]), (32400, [1, 3, 8, 8]), (25920, [1, 4, 7, 8]), (25920, [1, 5, 6, 8])]

def node20Piece23Output_sector0_chunk2 : RawPoly ℕ := [(207360, [1, 19]), (4320, [2, 3, 7, 8]), (4320, [3, 3, 6, 8]), (4320, [3, 4, 5, 8]), (34560, [3, 17]), (12960, [8, 12])]

def node20Piece23Output_sector0 : RawPoly ℕ := [node20Piece23Output_sector0_chunk0, node20Piece23Output_sector0_chunk1, node20Piece23Output_sector0_chunk2].flatten

def node20Piece23Output : SectorVector := [(0, node20Piece23Output_sector0)]

def node20Piece23UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 3, 8])]

def node20Piece23UnitInput_sector0 : RawPoly ℕ := [node20Piece23UnitInput_sector0_chunk0].flatten

def node20Piece23UnitInput : SectorVector := [(0, node20Piece23UnitInput_sector0)]

def node20Piece23UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 3, 4, 8]), (12, [1, 1, 1, 1, 2, 3, 3, 8]), (96, [1, 1, 1, 1, 3, 13]), (36, [1, 1, 1, 1, 8, 8]), (4, [1, 1, 1, 2, 2, 2, 3, 8]), (192, [1, 1, 1, 2, 3, 12]), (72, [1, 1, 1, 2, 7, 8]), (192, [1, 1, 1, 3, 3, 11]), (192, [1, 1, 1, 3, 4, 10]), (192, [1, 1, 1, 3, 5, 9]), (268, [1, 1, 1, 3, 6, 8]), (96, [1, 1, 1, 3, 7, 7]), (72, [1, 1, 1, 4, 5, 8]), (576, [1, 1, 1, 17]), (96, [1, 1, 2, 2, 3, 11]), (36, [1, 1, 2, 2, 6, 8]), (192, [1, 1, 2, 3, 3, 10]), (192, [1, 1, 2, 3, 4, 9]), (312, [1, 1, 2, 3, 5, 8]), (192, [1, 1, 2, 3, 6, 7]), (36, [1, 1, 2, 4, 4, 8]), (576, [1, 1, 2, 16]), (96, [1, 1, 3, 3, 3, 9]), (286, [1, 1, 3, 3, 4, 8])]

def node20Piece23UnitOutput_sector0_chunk1 : RawPoly ℕ := [(192, [1, 1, 3, 3, 5, 7]), (96, [1, 1, 3, 3, 6, 6]), (96, [1, 1, 3, 4, 4, 7]), (192, [1, 1, 3, 4, 5, 6]), (32, [1, 1, 3, 5, 5, 5]), (-4240, [1, 1, 3, 15]), (576, [1, 1, 4, 14]), (576, [1, 1, 5, 13]), (576, [1, 1, 6, 12]), (576, [1, 1, 7, 11]), (120, [1, 1, 8, 10]), (288, [1, 1, 9, 9]), (24, [1, 2, 2, 3, 4, 8]), (24, [1, 2, 3, 3, 3, 8]), (384, [1, 2, 3, 14]), (144, [1, 2, 8, 9]), (384, [1, 3, 3, 13]), (384, [1, 3, 4, 12]), (384, [1, 3, 5, 11]), (384, [1, 3, 6, 10]), (384, [1, 3, 7, 9]), (180, [1, 3, 8, 8]), (144, [1, 4, 7, 8]), (144, [1, 5, 6, 8])]

def node20Piece23UnitOutput_sector0_chunk2 : RawPoly ℕ := [(1152, [1, 19]), (24, [2, 3, 7, 8]), (24, [3, 3, 6, 8]), (24, [3, 4, 5, 8]), (192, [3, 17]), (72, [8, 12])]

def node20Piece23UnitOutput_sector0 : RawPoly ℕ := [node20Piece23UnitOutput_sector0_chunk0, node20Piece23UnitOutput_sector0_chunk1, node20Piece23UnitOutput_sector0_chunk2].flatten

def node20Piece23UnitOutput : SectorVector := [(0, node20Piece23UnitOutput_sector0)]

theorem node20Piece23_check : VectorCertificate (neutralBoundS JR (-4) node20Piece23UnitInput) node20Piece23UnitOutput := by decide +kernel

theorem node20Piece23_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece23Input) = evaluate node20Piece23Output :=
  mode_of_scaled _ _ (180) node20Piece23UnitInput node20Piece23UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece23_check)

def node20Piece24Input_sector0 : RawPoly ℕ := [(-1440/7, [1, 1, 4, 7])]

def node20Piece24Input : SectorVector := [(0, node20Piece24Input_sector0)]
def node20Piece24Output_sector0_chunk0 : RawPoly ℕ := [(-5760/7, [1, 1, 1, 1, 1, 4, 4, 7]), (-17280/7, [1, 1, 1, 1, 2, 3, 4, 7]), (-17280, [1, 1, 1, 1, 4, 12]), (-69120/7, [1, 1, 1, 1, 7, 9]), (-5760/7, [1, 1, 1, 2, 2, 2, 4, 7]), (-34560, [1, 1, 1, 2, 4, 11]), (-138240/7, [1, 1, 1, 2, 7, 8]), (-34560, [1, 1, 1, 3, 4, 10]), (-138240/7, [1, 1, 1, 3, 7, 7]), (-34560, [1, 1, 1, 4, 4, 9]), (-34560, [1, 1, 1, 4, 5, 8]), (-385920/7, [1, 1, 1, 4, 6, 7]), (-69120/7, [1, 1, 1, 5, 5, 7]), (-138240, [1, 1, 1, 17]), (-17280, [1, 1, 2, 2, 4, 10]), (-69120/7, [1, 1, 2, 2, 7, 7]), (-34560, [1, 1, 2, 3, 4, 9]), (-138240/7, [1, 1, 2, 3, 6, 7]), (-34560, [1, 1, 2, 4, 4, 8]), (-449280/7, [1, 1, 2, 4, 5, 7]), (-17280, [1, 1, 2, 4, 6, 6]), (-138240, [1, 1, 2, 16]), (-17280, [1, 1, 3, 3, 4, 8]), (-69120/7, [1, 1, 3, 3, 5, 7])]

def node20Piece24Output_sector0_chunk1 : RawPoly ℕ := [(-394560/7, [1, 1, 3, 4, 4, 7]), (-34560, [1, 1, 3, 4, 5, 6]), (-138240, [1, 1, 3, 15]), (-17280, [1, 1, 4, 4, 4, 6]), (-17280, [1, 1, 4, 4, 5, 5]), (570240, [1, 1, 4, 14]), (-138240, [1, 1, 5, 13]), (-138240, [1, 1, 6, 12]), (311040/7, [1, 1, 7, 11]), (-138240, [1, 1, 8, 10]), (-69120, [1, 1, 9, 9]), (-34560/7, [1, 2, 2, 4, 4, 7]), (-34560/7, [1, 2, 3, 3, 4, 7]), (-69120, [1, 2, 4, 13]), (-276480/7, [1, 2, 7, 10]), (-69120, [1, 3, 4, 12]), (-276480/7, [1, 3, 7, 9]), (-69120, [1, 4, 4, 11]), (-69120, [1, 4, 5, 10]), (-69120, [1, 4, 6, 9]), (-535680/7, [1, 4, 7, 8]), (-276480/7, [1, 5, 7, 7]), (-138240/7, [1, 6, 6, 7]), (-276480, [1, 19])]

def node20Piece24Output_sector0_chunk2 : RawPoly ℕ := [(-34560/7, [2, 4, 7, 7]), (-34560/7, [3, 4, 6, 7]), (-34560/7, [4, 4, 5, 7]), (-34560, [4, 16]), (-138240/7, [7, 13])]

def node20Piece24Output_sector0 : RawPoly ℕ := [node20Piece24Output_sector0_chunk0, node20Piece24Output_sector0_chunk1, node20Piece24Output_sector0_chunk2].flatten

def node20Piece24Output : SectorVector := [(0, node20Piece24Output_sector0)]

def node20Piece24UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 4, 7])]

def node20Piece24UnitInput_sector0 : RawPoly ℕ := [node20Piece24UnitInput_sector0_chunk0].flatten

def node20Piece24UnitInput : SectorVector := [(0, node20Piece24UnitInput_sector0)]

def node20Piece24UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 4, 4, 7]), (12, [1, 1, 1, 1, 2, 3, 4, 7]), (84, [1, 1, 1, 1, 4, 12]), (48, [1, 1, 1, 1, 7, 9]), (4, [1, 1, 1, 2, 2, 2, 4, 7]), (168, [1, 1, 1, 2, 4, 11]), (96, [1, 1, 1, 2, 7, 8]), (168, [1, 1, 1, 3, 4, 10]), (96, [1, 1, 1, 3, 7, 7]), (168, [1, 1, 1, 4, 4, 9]), (168, [1, 1, 1, 4, 5, 8]), (268, [1, 1, 1, 4, 6, 7]), (48, [1, 1, 1, 5, 5, 7]), (672, [1, 1, 1, 17]), (84, [1, 1, 2, 2, 4, 10]), (48, [1, 1, 2, 2, 7, 7]), (168, [1, 1, 2, 3, 4, 9]), (96, [1, 1, 2, 3, 6, 7]), (168, [1, 1, 2, 4, 4, 8]), (312, [1, 1, 2, 4, 5, 7]), (84, [1, 1, 2, 4, 6, 6]), (672, [1, 1, 2, 16]), (84, [1, 1, 3, 3, 4, 8]), (48, [1, 1, 3, 3, 5, 7])]

def node20Piece24UnitOutput_sector0_chunk1 : RawPoly ℕ := [(274, [1, 1, 3, 4, 4, 7]), (168, [1, 1, 3, 4, 5, 6]), (672, [1, 1, 3, 15]), (84, [1, 1, 4, 4, 4, 6]), (84, [1, 1, 4, 4, 5, 5]), (-2772, [1, 1, 4, 14]), (672, [1, 1, 5, 13]), (672, [1, 1, 6, 12]), (-216, [1, 1, 7, 11]), (672, [1, 1, 8, 10]), (336, [1, 1, 9, 9]), (24, [1, 2, 2, 4, 4, 7]), (24, [1, 2, 3, 3, 4, 7]), (336, [1, 2, 4, 13]), (192, [1, 2, 7, 10]), (336, [1, 3, 4, 12]), (192, [1, 3, 7, 9]), (336, [1, 4, 4, 11]), (336, [1, 4, 5, 10]), (336, [1, 4, 6, 9]), (372, [1, 4, 7, 8]), (192, [1, 5, 7, 7]), (96, [1, 6, 6, 7]), (1344, [1, 19])]

def node20Piece24UnitOutput_sector0_chunk2 : RawPoly ℕ := [(24, [2, 4, 7, 7]), (24, [3, 4, 6, 7]), (24, [4, 4, 5, 7]), (168, [4, 16]), (96, [7, 13])]

def node20Piece24UnitOutput_sector0 : RawPoly ℕ := [node20Piece24UnitOutput_sector0_chunk0, node20Piece24UnitOutput_sector0_chunk1, node20Piece24UnitOutput_sector0_chunk2].flatten

def node20Piece24UnitOutput : SectorVector := [(0, node20Piece24UnitOutput_sector0)]

theorem node20Piece24_check : VectorCertificate (neutralBoundS JR (-4) node20Piece24UnitInput) node20Piece24UnitOutput := by decide +kernel

theorem node20Piece24_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece24Input) = evaluate node20Piece24Output :=
  mode_of_scaled _ _ (-1440/7) node20Piece24UnitInput node20Piece24UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece24_check)

def node20Piece25Input_sector0 : RawPoly ℕ := [(64, [1, 1, 5, 6])]

def node20Piece25Input : SectorVector := [(0, node20Piece25Input_sector0)]
def node20Piece25Output_sector0_chunk0 : RawPoly ℕ := [(256, [1, 1, 1, 1, 1, 4, 5, 6]), (768, [1, 1, 1, 1, 2, 3, 5, 6]), (4608, [1, 1, 1, 1, 5, 11]), (3840, [1, 1, 1, 1, 6, 10]), (256, [1, 1, 1, 2, 2, 2, 5, 6]), (9216, [1, 1, 1, 2, 5, 10]), (7680, [1, 1, 1, 2, 6, 9]), (9216, [1, 1, 1, 3, 5, 9]), (7680, [1, 1, 1, 3, 6, 8]), (9216, [1, 1, 1, 4, 5, 8]), (7680, [1, 1, 1, 4, 6, 7]), (9216, [1, 1, 1, 5, 5, 7]), (12544, [1, 1, 1, 5, 6, 6]), (46080, [1, 1, 1, 17]), (4608, [1, 1, 2, 2, 5, 9]), (3840, [1, 1, 2, 2, 6, 8]), (9216, [1, 1, 2, 3, 5, 8]), (7680, [1, 1, 2, 3, 6, 7]), (9216, [1, 1, 2, 4, 5, 7]), (7680, [1, 1, 2, 4, 6, 6]), (16128, [1, 1, 2, 5, 5, 6]), (46080, [1, 1, 2, 16]), (4608, [1, 1, 3, 3, 5, 7]), (3840, [1, 1, 3, 3, 6, 6])]

def node20Piece25Output_sector0_chunk1 : RawPoly ℕ := [(20608, [1, 1, 3, 4, 5, 6]), (4608, [1, 1, 3, 5, 5, 5]), (46080, [1, 1, 3, 15]), (1280, [1, 1, 4, 4, 4, 6]), (4608, [1, 1, 4, 4, 5, 5]), (46080, [1, 1, 4, 14]), (-104448, [1, 1, 5, 13]), (-50560, [1, 1, 6, 12]), (46080, [1, 1, 7, 11]), (46080, [1, 1, 8, 10]), (23040, [1, 1, 9, 9]), (1536, [1, 2, 2, 4, 5, 6]), (1536, [1, 2, 3, 3, 5, 6]), (18432, [1, 2, 5, 12]), (15360, [1, 2, 6, 11]), (18432, [1, 3, 5, 11]), (15360, [1, 3, 6, 10]), (18432, [1, 4, 5, 10]), (15360, [1, 4, 6, 9]), (18432, [1, 5, 5, 9]), (23808, [1, 5, 6, 8]), (9216, [1, 5, 7, 7]), (15360, [1, 6, 6, 7]), (92160, [1, 19])]

def node20Piece25Output_sector0_chunk2 : RawPoly ℕ := [(1536, [2, 5, 6, 7]), (1536, [3, 5, 6, 6]), (1536, [4, 5, 5, 6]), (9216, [5, 15]), (7680, [6, 14])]

def node20Piece25Output_sector0 : RawPoly ℕ := [node20Piece25Output_sector0_chunk0, node20Piece25Output_sector0_chunk1, node20Piece25Output_sector0_chunk2].flatten

def node20Piece25Output : SectorVector := [(0, node20Piece25Output_sector0)]

def node20Piece25UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 5, 6])]

def node20Piece25UnitInput_sector0 : RawPoly ℕ := [node20Piece25UnitInput_sector0_chunk0].flatten

def node20Piece25UnitInput : SectorVector := [(0, node20Piece25UnitInput_sector0)]

def node20Piece25UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 4, 5, 6]), (12, [1, 1, 1, 1, 2, 3, 5, 6]), (72, [1, 1, 1, 1, 5, 11]), (60, [1, 1, 1, 1, 6, 10]), (4, [1, 1, 1, 2, 2, 2, 5, 6]), (144, [1, 1, 1, 2, 5, 10]), (120, [1, 1, 1, 2, 6, 9]), (144, [1, 1, 1, 3, 5, 9]), (120, [1, 1, 1, 3, 6, 8]), (144, [1, 1, 1, 4, 5, 8]), (120, [1, 1, 1, 4, 6, 7]), (144, [1, 1, 1, 5, 5, 7]), (196, [1, 1, 1, 5, 6, 6]), (720, [1, 1, 1, 17]), (72, [1, 1, 2, 2, 5, 9]), (60, [1, 1, 2, 2, 6, 8]), (144, [1, 1, 2, 3, 5, 8]), (120, [1, 1, 2, 3, 6, 7]), (144, [1, 1, 2, 4, 5, 7]), (120, [1, 1, 2, 4, 6, 6]), (252, [1, 1, 2, 5, 5, 6]), (720, [1, 1, 2, 16]), (72, [1, 1, 3, 3, 5, 7]), (60, [1, 1, 3, 3, 6, 6])]

def node20Piece25UnitOutput_sector0_chunk1 : RawPoly ℕ := [(322, [1, 1, 3, 4, 5, 6]), (72, [1, 1, 3, 5, 5, 5]), (720, [1, 1, 3, 15]), (20, [1, 1, 4, 4, 4, 6]), (72, [1, 1, 4, 4, 5, 5]), (720, [1, 1, 4, 14]), (-1632, [1, 1, 5, 13]), (-790, [1, 1, 6, 12]), (720, [1, 1, 7, 11]), (720, [1, 1, 8, 10]), (360, [1, 1, 9, 9]), (24, [1, 2, 2, 4, 5, 6]), (24, [1, 2, 3, 3, 5, 6]), (288, [1, 2, 5, 12]), (240, [1, 2, 6, 11]), (288, [1, 3, 5, 11]), (240, [1, 3, 6, 10]), (288, [1, 4, 5, 10]), (240, [1, 4, 6, 9]), (288, [1, 5, 5, 9]), (372, [1, 5, 6, 8]), (144, [1, 5, 7, 7]), (240, [1, 6, 6, 7]), (1440, [1, 19])]

def node20Piece25UnitOutput_sector0_chunk2 : RawPoly ℕ := [(24, [2, 5, 6, 7]), (24, [3, 5, 6, 6]), (24, [4, 5, 5, 6]), (144, [5, 15]), (120, [6, 14])]

def node20Piece25UnitOutput_sector0 : RawPoly ℕ := [node20Piece25UnitOutput_sector0_chunk0, node20Piece25UnitOutput_sector0_chunk1, node20Piece25UnitOutput_sector0_chunk2].flatten

def node20Piece25UnitOutput : SectorVector := [(0, node20Piece25UnitOutput_sector0)]

theorem node20Piece25_check : VectorCertificate (neutralBoundS JR (-4) node20Piece25UnitInput) node20Piece25UnitOutput := by decide +kernel

theorem node20Piece25_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece25Input) = evaluate node20Piece25Output :=
  mode_of_scaled _ _ (64) node20Piece25UnitInput node20Piece25UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece25_check)

def node20Piece26Input_sector0 : RawPoly ℕ := [(-340, [1, 2, 2, 2, 2, 4])]

def node20Piece26Input : SectorVector := [(0, node20Piece26Input_sector0)]
def node20Piece26Output_sector0_chunk0 : RawPoly ℕ := [(-1360, [1, 1, 1, 1, 2, 2, 2, 2, 4, 4]), (-4080, [1, 1, 1, 2, 2, 2, 2, 2, 3, 4]), (-16320, [1, 1, 1, 2, 2, 2, 2, 9]), (-32640, [1, 1, 1, 2, 2, 2, 4, 7]), (-1360, [1, 1, 2, 2, 2, 2, 2, 2, 2, 4]), (-32640, [1, 1, 2, 2, 2, 2, 2, 8]), (-32640, [1, 1, 2, 2, 2, 2, 3, 7]), (-95200, [1, 1, 2, 2, 2, 2, 4, 6]), (-16320, [1, 1, 2, 2, 2, 2, 5, 5]), (-65280, [1, 1, 2, 2, 2, 3, 4, 5]), (-32640, [1, 1, 2, 2, 2, 4, 4, 4]), (-261120, [1, 1, 2, 2, 2, 12]), (-195840, [1, 1, 2, 2, 4, 10]), (-16320, [1, 2, 2, 2, 2, 2, 2, 7]), (-32640, [1, 2, 2, 2, 2, 2, 3, 6]), (-73440, [1, 2, 2, 2, 2, 2, 4, 5]), (-16320, [1, 2, 2, 2, 2, 3, 3, 5]), (-93160, [1, 2, 2, 2, 2, 3, 4, 4]), (73440, [1, 2, 2, 2, 2, 11]), (-10880, [1, 2, 2, 2, 3, 3, 3, 4]), (-261120, [1, 2, 2, 2, 3, 10]), (-141440, [1, 2, 2, 2, 4, 9]), (-261120, [1, 2, 2, 2, 5, 8]), (-261120, [1, 2, 2, 2, 6, 7])]

def node20Piece26Output_sector0_chunk1 : RawPoly ℕ := [(-195840, [1, 2, 2, 3, 4, 8]), (-195840, [1, 2, 2, 4, 4, 7]), (-195840, [1, 2, 2, 4, 5, 6]), (-783360, [1, 2, 2, 15]), (-261120, [1, 2, 4, 13]), (-4080, [2, 2, 2, 2, 2, 2, 4, 4]), (-4080, [2, 2, 2, 2, 2, 3, 3, 4]), (-32640, [2, 2, 2, 2, 2, 10]), (-32640, [2, 2, 2, 2, 3, 9]), (-67320, [2, 2, 2, 2, 4, 8]), (-32640, [2, 2, 2, 2, 5, 7]), (-16320, [2, 2, 2, 2, 6, 6]), (-65280, [2, 2, 2, 3, 4, 7]), (-65280, [2, 2, 2, 4, 4, 6]), (-32640, [2, 2, 2, 4, 5, 5]), (-261120, [2, 2, 2, 14]), (-195840, [2, 2, 4, 12])]

def node20Piece26Output_sector0 : RawPoly ℕ := [node20Piece26Output_sector0_chunk0, node20Piece26Output_sector0_chunk1].flatten

def node20Piece26Output : SectorVector := [(0, node20Piece26Output_sector0)]

def node20Piece26UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 2, 2, 2, 2, 4])]

def node20Piece26UnitInput_sector0 : RawPoly ℕ := [node20Piece26UnitInput_sector0_chunk0].flatten

def node20Piece26UnitInput : SectorVector := [(0, node20Piece26UnitInput_sector0)]

def node20Piece26UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 2, 2, 2, 2, 4, 4]), (12, [1, 1, 1, 2, 2, 2, 2, 2, 3, 4]), (48, [1, 1, 1, 2, 2, 2, 2, 9]), (96, [1, 1, 1, 2, 2, 2, 4, 7]), (4, [1, 1, 2, 2, 2, 2, 2, 2, 2, 4]), (96, [1, 1, 2, 2, 2, 2, 2, 8]), (96, [1, 1, 2, 2, 2, 2, 3, 7]), (280, [1, 1, 2, 2, 2, 2, 4, 6]), (48, [1, 1, 2, 2, 2, 2, 5, 5]), (192, [1, 1, 2, 2, 2, 3, 4, 5]), (96, [1, 1, 2, 2, 2, 4, 4, 4]), (768, [1, 1, 2, 2, 2, 12]), (576, [1, 1, 2, 2, 4, 10]), (48, [1, 2, 2, 2, 2, 2, 2, 7]), (96, [1, 2, 2, 2, 2, 2, 3, 6]), (216, [1, 2, 2, 2, 2, 2, 4, 5]), (48, [1, 2, 2, 2, 2, 3, 3, 5]), (274, [1, 2, 2, 2, 2, 3, 4, 4]), (-216, [1, 2, 2, 2, 2, 11]), (32, [1, 2, 2, 2, 3, 3, 3, 4]), (768, [1, 2, 2, 2, 3, 10]), (416, [1, 2, 2, 2, 4, 9]), (768, [1, 2, 2, 2, 5, 8]), (768, [1, 2, 2, 2, 6, 7])]

def node20Piece26UnitOutput_sector0_chunk1 : RawPoly ℕ := [(576, [1, 2, 2, 3, 4, 8]), (576, [1, 2, 2, 4, 4, 7]), (576, [1, 2, 2, 4, 5, 6]), (2304, [1, 2, 2, 15]), (768, [1, 2, 4, 13]), (12, [2, 2, 2, 2, 2, 2, 4, 4]), (12, [2, 2, 2, 2, 2, 3, 3, 4]), (96, [2, 2, 2, 2, 2, 10]), (96, [2, 2, 2, 2, 3, 9]), (198, [2, 2, 2, 2, 4, 8]), (96, [2, 2, 2, 2, 5, 7]), (48, [2, 2, 2, 2, 6, 6]), (192, [2, 2, 2, 3, 4, 7]), (192, [2, 2, 2, 4, 4, 6]), (96, [2, 2, 2, 4, 5, 5]), (768, [2, 2, 2, 14]), (576, [2, 2, 4, 12])]

def node20Piece26UnitOutput_sector0 : RawPoly ℕ := [node20Piece26UnitOutput_sector0_chunk0, node20Piece26UnitOutput_sector0_chunk1].flatten

def node20Piece26UnitOutput : SectorVector := [(0, node20Piece26UnitOutput_sector0)]

theorem node20Piece26_check : VectorCertificate (neutralBoundS JR (-4) node20Piece26UnitInput) node20Piece26UnitOutput := by decide +kernel

theorem node20Piece26_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece26Input) = evaluate node20Piece26Output :=
  mode_of_scaled _ _ (-340) node20Piece26UnitInput node20Piece26UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece26_check)

def node20Piece27Input_sector0 : RawPoly ℕ := [(400/3, [1, 2, 2, 2, 3, 3])]

def node20Piece27Input : SectorVector := [(0, node20Piece27Input_sector0)]
def node20Piece27Output_sector0_chunk0 : RawPoly ℕ := [(1600/3, [1, 1, 1, 1, 2, 2, 2, 3, 3, 4]), (1600, [1, 1, 1, 2, 2, 2, 2, 3, 3, 3]), (9600, [1, 1, 1, 2, 2, 2, 3, 8]), (9600, [1, 1, 1, 2, 2, 3, 3, 7]), (1600/3, [1, 1, 2, 2, 2, 2, 2, 2, 3, 3]), (19200, [1, 1, 2, 2, 2, 2, 3, 7]), (112000/3, [1, 1, 2, 2, 2, 3, 3, 6]), (19200, [1, 1, 2, 2, 2, 3, 4, 5]), (28800, [1, 1, 2, 2, 2, 12]), (19200, [1, 1, 2, 2, 3, 3, 3, 5]), (9600, [1, 1, 2, 2, 3, 3, 4, 4]), (115200, [1, 1, 2, 2, 3, 11]), (38400, [1, 1, 2, 3, 3, 10]), (9600, [1, 2, 2, 2, 2, 2, 3, 6]), (32000, [1, 2, 2, 2, 2, 3, 3, 5]), (9600, [1, 2, 2, 2, 2, 3, 4, 4]), (28800, [1, 2, 2, 2, 2, 11]), (100000/3, [1, 2, 2, 2, 3, 3, 3, 4]), (3200, [1, 2, 2, 2, 3, 10]), (28800, [1, 2, 2, 2, 4, 9]), (28800, [1, 2, 2, 2, 5, 8]), (28800, [1, 2, 2, 2, 6, 7]), (3200, [1, 2, 2, 3, 3, 3, 3, 3]), (60800, [1, 2, 2, 3, 3, 9])]

def node20Piece27Output_sector0_chunk1 : RawPoly ℕ := [(115200, [1, 2, 2, 3, 4, 8]), (115200, [1, 2, 2, 3, 5, 7]), (57600, [1, 2, 2, 3, 6, 6]), (172800, [1, 2, 2, 15]), (38400, [1, 2, 3, 3, 3, 8]), (38400, [1, 2, 3, 3, 4, 7]), (38400, [1, 2, 3, 3, 5, 6]), (230400, [1, 2, 3, 14]), (25600, [1, 3, 3, 13]), (1600, [2, 2, 2, 2, 2, 3, 3, 4]), (1600, [2, 2, 2, 2, 3, 3, 3, 3]), (19200, [2, 2, 2, 2, 3, 9]), (26400, [2, 2, 2, 3, 3, 8]), (19200, [2, 2, 2, 3, 4, 7]), (19200, [2, 2, 2, 3, 5, 6]), (28800, [2, 2, 2, 14]), (19200, [2, 2, 3, 3, 3, 7]), (19200, [2, 2, 3, 3, 4, 6]), (9600, [2, 2, 3, 3, 5, 5]), (115200, [2, 2, 3, 13]), (38400, [2, 3, 3, 12])]

def node20Piece27Output_sector0 : RawPoly ℕ := [node20Piece27Output_sector0_chunk0, node20Piece27Output_sector0_chunk1].flatten

def node20Piece27Output : SectorVector := [(0, node20Piece27Output_sector0)]

def node20Piece27UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 2, 2, 2, 3, 3])]

def node20Piece27UnitInput_sector0 : RawPoly ℕ := [node20Piece27UnitInput_sector0_chunk0].flatten

def node20Piece27UnitInput : SectorVector := [(0, node20Piece27UnitInput_sector0)]

def node20Piece27UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 2, 2, 2, 3, 3, 4]), (12, [1, 1, 1, 2, 2, 2, 2, 3, 3, 3]), (72, [1, 1, 1, 2, 2, 2, 3, 8]), (72, [1, 1, 1, 2, 2, 3, 3, 7]), (4, [1, 1, 2, 2, 2, 2, 2, 2, 3, 3]), (144, [1, 1, 2, 2, 2, 2, 3, 7]), (280, [1, 1, 2, 2, 2, 3, 3, 6]), (144, [1, 1, 2, 2, 2, 3, 4, 5]), (216, [1, 1, 2, 2, 2, 12]), (144, [1, 1, 2, 2, 3, 3, 3, 5]), (72, [1, 1, 2, 2, 3, 3, 4, 4]), (864, [1, 1, 2, 2, 3, 11]), (288, [1, 1, 2, 3, 3, 10]), (72, [1, 2, 2, 2, 2, 2, 3, 6]), (240, [1, 2, 2, 2, 2, 3, 3, 5]), (72, [1, 2, 2, 2, 2, 3, 4, 4]), (216, [1, 2, 2, 2, 2, 11]), (250, [1, 2, 2, 2, 3, 3, 3, 4]), (24, [1, 2, 2, 2, 3, 10]), (216, [1, 2, 2, 2, 4, 9]), (216, [1, 2, 2, 2, 5, 8]), (216, [1, 2, 2, 2, 6, 7]), (24, [1, 2, 2, 3, 3, 3, 3, 3]), (456, [1, 2, 2, 3, 3, 9])]

def node20Piece27UnitOutput_sector0_chunk1 : RawPoly ℕ := [(864, [1, 2, 2, 3, 4, 8]), (864, [1, 2, 2, 3, 5, 7]), (432, [1, 2, 2, 3, 6, 6]), (1296, [1, 2, 2, 15]), (288, [1, 2, 3, 3, 3, 8]), (288, [1, 2, 3, 3, 4, 7]), (288, [1, 2, 3, 3, 5, 6]), (1728, [1, 2, 3, 14]), (192, [1, 3, 3, 13]), (12, [2, 2, 2, 2, 2, 3, 3, 4]), (12, [2, 2, 2, 2, 3, 3, 3, 3]), (144, [2, 2, 2, 2, 3, 9]), (198, [2, 2, 2, 3, 3, 8]), (144, [2, 2, 2, 3, 4, 7]), (144, [2, 2, 2, 3, 5, 6]), (216, [2, 2, 2, 14]), (144, [2, 2, 3, 3, 3, 7]), (144, [2, 2, 3, 3, 4, 6]), (72, [2, 2, 3, 3, 5, 5]), (864, [2, 2, 3, 13]), (288, [2, 3, 3, 12])]

def node20Piece27UnitOutput_sector0 : RawPoly ℕ := [node20Piece27UnitOutput_sector0_chunk0, node20Piece27UnitOutput_sector0_chunk1].flatten

def node20Piece27UnitOutput : SectorVector := [(0, node20Piece27UnitOutput_sector0)]

theorem node20Piece27_check : VectorCertificate (neutralBoundS JR (-4) node20Piece27UnitInput) node20Piece27UnitOutput := by decide +kernel

theorem node20Piece27_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece27Input) = evaluate node20Piece27Output :=
  mode_of_scaled _ _ (400/3) node20Piece27UnitInput node20Piece27UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece27_check)

def node20Piece28Input_sector0 : RawPoly ℕ := [(-165, [1, 2, 2, 8])]

def node20Piece28Input : SectorVector := [(0, node20Piece28Input_sector0)]
def node20Piece28Output_sector0_chunk0 : RawPoly ℕ := [(-660, [1, 1, 1, 1, 2, 2, 4, 8]), (-1980, [1, 1, 1, 2, 2, 2, 3, 8]), (-15840, [1, 1, 1, 2, 2, 13]), (-7920, [1, 1, 1, 2, 7, 8]), (-660, [1, 1, 2, 2, 2, 2, 2, 8]), (-31680, [1, 1, 2, 2, 2, 12]), (-31680, [1, 1, 2, 2, 3, 11]), (-31680, [1, 1, 2, 2, 4, 10]), (-31680, [1, 1, 2, 2, 5, 9]), (-46200, [1, 1, 2, 2, 6, 8]), (-15840, [1, 1, 2, 2, 7, 7]), (-15840, [1, 1, 2, 3, 5, 8]), (-7920, [1, 1, 2, 4, 4, 8]), (-126720, [1, 1, 2, 16]), (-15840, [1, 1, 8, 10]), (-15840, [1, 2, 2, 2, 2, 11]), (-31680, [1, 2, 2, 2, 3, 10]), (-31680, [1, 2, 2, 2, 4, 9]), (-43560, [1, 2, 2, 2, 5, 8]), (-31680, [1, 2, 2, 2, 6, 7]), (-15840, [1, 2, 2, 3, 3, 9]), (-53130, [1, 2, 2, 3, 4, 8]), (-31680, [1, 2, 2, 3, 5, 7]), (-15840, [1, 2, 2, 3, 6, 6])]

def node20Piece28Output_sector0_chunk1 : RawPoly ℕ := [(-15840, [1, 2, 2, 4, 4, 7]), (-31680, [1, 2, 2, 4, 5, 6]), (-5280, [1, 2, 2, 5, 5, 5]), (699600, [1, 2, 2, 15]), (-2640, [1, 2, 3, 3, 3, 8]), (-126720, [1, 2, 3, 14]), (-126720, [1, 2, 4, 13]), (-126720, [1, 2, 5, 12]), (-126720, [1, 2, 6, 11]), (-126720, [1, 2, 7, 10]), (-66000, [1, 2, 8, 9]), (-15840, [1, 3, 8, 8]), (-15840, [1, 4, 7, 8]), (-15840, [1, 5, 6, 8]), (-126720, [1, 19]), (-1980, [2, 2, 2, 2, 4, 8]), (-1980, [2, 2, 2, 3, 3, 8]), (-31680, [2, 2, 2, 14]), (-31680, [2, 2, 3, 13]), (-31680, [2, 2, 4, 12]), (-31680, [2, 2, 5, 11]), (-31680, [2, 2, 6, 10]), (-31680, [2, 2, 7, 9]), (-16830, [2, 2, 8, 8])]

def node20Piece28Output_sector0_chunk2 : RawPoly ℕ := [(-15840, [2, 3, 7, 8]), (-15840, [2, 4, 6, 8]), (-7920, [2, 5, 5, 8]), (-126720, [2, 18]), (-15840, [8, 12])]

def node20Piece28Output_sector0 : RawPoly ℕ := [node20Piece28Output_sector0_chunk0, node20Piece28Output_sector0_chunk1, node20Piece28Output_sector0_chunk2].flatten

def node20Piece28Output : SectorVector := [(0, node20Piece28Output_sector0)]

def node20Piece28UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 2, 2, 8])]

def node20Piece28UnitInput_sector0 : RawPoly ℕ := [node20Piece28UnitInput_sector0_chunk0].flatten

def node20Piece28UnitInput : SectorVector := [(0, node20Piece28UnitInput_sector0)]

def node20Piece28UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 2, 2, 4, 8]), (12, [1, 1, 1, 2, 2, 2, 3, 8]), (96, [1, 1, 1, 2, 2, 13]), (48, [1, 1, 1, 2, 7, 8]), (4, [1, 1, 2, 2, 2, 2, 2, 8]), (192, [1, 1, 2, 2, 2, 12]), (192, [1, 1, 2, 2, 3, 11]), (192, [1, 1, 2, 2, 4, 10]), (192, [1, 1, 2, 2, 5, 9]), (280, [1, 1, 2, 2, 6, 8]), (96, [1, 1, 2, 2, 7, 7]), (96, [1, 1, 2, 3, 5, 8]), (48, [1, 1, 2, 4, 4, 8]), (768, [1, 1, 2, 16]), (96, [1, 1, 8, 10]), (96, [1, 2, 2, 2, 2, 11]), (192, [1, 2, 2, 2, 3, 10]), (192, [1, 2, 2, 2, 4, 9]), (264, [1, 2, 2, 2, 5, 8]), (192, [1, 2, 2, 2, 6, 7]), (96, [1, 2, 2, 3, 3, 9]), (322, [1, 2, 2, 3, 4, 8]), (192, [1, 2, 2, 3, 5, 7]), (96, [1, 2, 2, 3, 6, 6])]

def node20Piece28UnitOutput_sector0_chunk1 : RawPoly ℕ := [(96, [1, 2, 2, 4, 4, 7]), (192, [1, 2, 2, 4, 5, 6]), (32, [1, 2, 2, 5, 5, 5]), (-4240, [1, 2, 2, 15]), (16, [1, 2, 3, 3, 3, 8]), (768, [1, 2, 3, 14]), (768, [1, 2, 4, 13]), (768, [1, 2, 5, 12]), (768, [1, 2, 6, 11]), (768, [1, 2, 7, 10]), (400, [1, 2, 8, 9]), (96, [1, 3, 8, 8]), (96, [1, 4, 7, 8]), (96, [1, 5, 6, 8]), (768, [1, 19]), (12, [2, 2, 2, 2, 4, 8]), (12, [2, 2, 2, 3, 3, 8]), (192, [2, 2, 2, 14]), (192, [2, 2, 3, 13]), (192, [2, 2, 4, 12]), (192, [2, 2, 5, 11]), (192, [2, 2, 6, 10]), (192, [2, 2, 7, 9]), (102, [2, 2, 8, 8])]

def node20Piece28UnitOutput_sector0_chunk2 : RawPoly ℕ := [(96, [2, 3, 7, 8]), (96, [2, 4, 6, 8]), (48, [2, 5, 5, 8]), (768, [2, 18]), (96, [8, 12])]

def node20Piece28UnitOutput_sector0 : RawPoly ℕ := [node20Piece28UnitOutput_sector0_chunk0, node20Piece28UnitOutput_sector0_chunk1, node20Piece28UnitOutput_sector0_chunk2].flatten

def node20Piece28UnitOutput : SectorVector := [(0, node20Piece28UnitOutput_sector0)]

theorem node20Piece28_check : VectorCertificate (neutralBoundS JR (-4) node20Piece28UnitInput) node20Piece28UnitOutput := by decide +kernel

theorem node20Piece28_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece28Input) = evaluate node20Piece28Output :=
  mode_of_scaled _ _ (-165) node20Piece28UnitInput node20Piece28UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece28_check)

def node20Piece29Input_sector0 : RawPoly ℕ := [(2880/7, [1, 2, 3, 7])]

def node20Piece29Input : SectorVector := [(0, node20Piece29Input_sector0)]
def node20Piece29Output_sector0_chunk0 : RawPoly ℕ := [(11520/7, [1, 1, 1, 1, 2, 3, 4, 7]), (34560/7, [1, 1, 1, 2, 2, 3, 3, 7]), (34560, [1, 1, 1, 2, 3, 12]), (103680/7, [1, 1, 1, 2, 7, 8]), (69120/7, [1, 1, 1, 3, 7, 7]), (11520/7, [1, 1, 2, 2, 2, 2, 3, 7]), (69120, [1, 1, 2, 2, 3, 11]), (207360/7, [1, 1, 2, 2, 7, 7]), (69120, [1, 1, 2, 3, 3, 10]), (69120, [1, 1, 2, 3, 4, 9]), (69120, [1, 1, 2, 3, 5, 8]), (115200, [1, 1, 2, 3, 6, 7]), (207360/7, [1, 1, 2, 4, 5, 7]), (207360, [1, 1, 2, 16]), (138240/7, [1, 1, 3, 3, 5, 7]), (69120/7, [1, 1, 3, 4, 4, 7]), (138240, [1, 1, 3, 15]), (414720/7, [1, 1, 7, 11]), (34560, [1, 2, 2, 2, 3, 10]), (103680/7, [1, 2, 2, 2, 6, 7]), (69120, [1, 2, 2, 3, 3, 9]), (69120, [1, 2, 2, 3, 4, 8]), (829440/7, [1, 2, 2, 3, 5, 7]), (34560, [1, 2, 2, 3, 6, 6])]

def node20Piece29Output_sector0_chunk1 : RawPoly ℕ := [(103680/7, [1, 2, 2, 4, 4, 7]), (207360, [1, 2, 2, 15]), (34560, [1, 2, 3, 3, 3, 8]), (823680/7, [1, 2, 3, 3, 4, 7]), (69120, [1, 2, 3, 3, 5, 6]), (34560, [1, 2, 3, 4, 4, 6]), (34560, [1, 2, 3, 4, 5, 5]), (-1140480, [1, 2, 3, 14]), (207360, [1, 2, 4, 13]), (207360, [1, 2, 5, 12]), (207360, [1, 2, 6, 11]), (345600/7, [1, 2, 7, 10]), (207360, [1, 2, 8, 9]), (23040/7, [1, 3, 3, 3, 3, 7]), (138240, [1, 3, 3, 13]), (138240, [1, 3, 4, 12]), (138240, [1, 3, 5, 11]), (138240, [1, 3, 6, 10]), (714240/7, [1, 3, 7, 9]), (69120, [1, 3, 8, 8]), (414720/7, [1, 4, 7, 8]), (414720/7, [1, 5, 7, 7]), (207360/7, [1, 6, 6, 7]), (414720, [1, 19])]

def node20Piece29Output_sector0_chunk2 : RawPoly ℕ := [(34560/7, [2, 2, 2, 3, 4, 7]), (34560/7, [2, 2, 3, 3, 3, 7]), (69120, [2, 2, 3, 13]), (207360/7, [2, 2, 7, 9]), (69120, [2, 3, 3, 12]), (69120, [2, 3, 4, 11]), (69120, [2, 3, 5, 10]), (69120, [2, 3, 6, 9]), (570240/7, [2, 3, 7, 8]), (207360/7, [2, 4, 7, 7]), (207360/7, [2, 5, 6, 7]), (207360, [2, 18]), (138240/7, [3, 3, 7, 7]), (138240/7, [3, 4, 6, 7]), (69120/7, [3, 5, 5, 7]), (138240, [3, 17]), (414720/7, [7, 13])]

def node20Piece29Output_sector0 : RawPoly ℕ := [node20Piece29Output_sector0_chunk0, node20Piece29Output_sector0_chunk1, node20Piece29Output_sector0_chunk2].flatten

def node20Piece29Output : SectorVector := [(0, node20Piece29Output_sector0)]

def node20Piece29UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 2, 3, 7])]

def node20Piece29UnitInput_sector0 : RawPoly ℕ := [node20Piece29UnitInput_sector0_chunk0].flatten

def node20Piece29UnitInput : SectorVector := [(0, node20Piece29UnitInput_sector0)]

def node20Piece29UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 2, 3, 4, 7]), (12, [1, 1, 1, 2, 2, 3, 3, 7]), (84, [1, 1, 1, 2, 3, 12]), (36, [1, 1, 1, 2, 7, 8]), (24, [1, 1, 1, 3, 7, 7]), (4, [1, 1, 2, 2, 2, 2, 3, 7]), (168, [1, 1, 2, 2, 3, 11]), (72, [1, 1, 2, 2, 7, 7]), (168, [1, 1, 2, 3, 3, 10]), (168, [1, 1, 2, 3, 4, 9]), (168, [1, 1, 2, 3, 5, 8]), (280, [1, 1, 2, 3, 6, 7]), (72, [1, 1, 2, 4, 5, 7]), (504, [1, 1, 2, 16]), (48, [1, 1, 3, 3, 5, 7]), (24, [1, 1, 3, 4, 4, 7]), (336, [1, 1, 3, 15]), (144, [1, 1, 7, 11]), (84, [1, 2, 2, 2, 3, 10]), (36, [1, 2, 2, 2, 6, 7]), (168, [1, 2, 2, 3, 3, 9]), (168, [1, 2, 2, 3, 4, 8]), (288, [1, 2, 2, 3, 5, 7]), (84, [1, 2, 2, 3, 6, 6])]

def node20Piece29UnitOutput_sector0_chunk1 : RawPoly ℕ := [(36, [1, 2, 2, 4, 4, 7]), (504, [1, 2, 2, 15]), (84, [1, 2, 3, 3, 3, 8]), (286, [1, 2, 3, 3, 4, 7]), (168, [1, 2, 3, 3, 5, 6]), (84, [1, 2, 3, 4, 4, 6]), (84, [1, 2, 3, 4, 5, 5]), (-2772, [1, 2, 3, 14]), (504, [1, 2, 4, 13]), (504, [1, 2, 5, 12]), (504, [1, 2, 6, 11]), (120, [1, 2, 7, 10]), (504, [1, 2, 8, 9]), (8, [1, 3, 3, 3, 3, 7]), (336, [1, 3, 3, 13]), (336, [1, 3, 4, 12]), (336, [1, 3, 5, 11]), (336, [1, 3, 6, 10]), (248, [1, 3, 7, 9]), (168, [1, 3, 8, 8]), (144, [1, 4, 7, 8]), (144, [1, 5, 7, 7]), (72, [1, 6, 6, 7]), (1008, [1, 19])]

def node20Piece29UnitOutput_sector0_chunk2 : RawPoly ℕ := [(12, [2, 2, 2, 3, 4, 7]), (12, [2, 2, 3, 3, 3, 7]), (168, [2, 2, 3, 13]), (72, [2, 2, 7, 9]), (168, [2, 3, 3, 12]), (168, [2, 3, 4, 11]), (168, [2, 3, 5, 10]), (168, [2, 3, 6, 9]), (198, [2, 3, 7, 8]), (72, [2, 4, 7, 7]), (72, [2, 5, 6, 7]), (504, [2, 18]), (48, [3, 3, 7, 7]), (48, [3, 4, 6, 7]), (24, [3, 5, 5, 7]), (336, [3, 17]), (144, [7, 13])]

def node20Piece29UnitOutput_sector0 : RawPoly ℕ := [node20Piece29UnitOutput_sector0_chunk0, node20Piece29UnitOutput_sector0_chunk1, node20Piece29UnitOutput_sector0_chunk2].flatten

def node20Piece29UnitOutput : SectorVector := [(0, node20Piece29UnitOutput_sector0)]

theorem node20Piece29_check : VectorCertificate (neutralBoundS JR (-4) node20Piece29UnitInput) node20Piece29UnitOutput := by decide +kernel

theorem node20Piece29_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece29Input) = evaluate node20Piece29Output :=
  mode_of_scaled _ _ (2880/7) node20Piece29UnitInput node20Piece29UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece29_check)

def node20Piece30Input_sector0 : RawPoly ℕ := [(-280, [1, 2, 4, 6])]

def node20Piece30Input : SectorVector := [(0, node20Piece30Input_sector0)]
def node20Piece30Output_sector0_chunk0 : RawPoly ℕ := [(-1120, [1, 1, 1, 1, 2, 4, 4, 6]), (-3360, [1, 1, 1, 2, 2, 3, 4, 6]), (-20160, [1, 1, 1, 2, 4, 11]), (-13440, [1, 1, 1, 2, 6, 9]), (-6720, [1, 1, 1, 4, 6, 7]), (-1120, [1, 1, 2, 2, 2, 2, 4, 6]), (-40320, [1, 1, 2, 2, 4, 10]), (-26880, [1, 1, 2, 2, 6, 8]), (-40320, [1, 1, 2, 3, 4, 9]), (-26880, [1, 1, 2, 3, 6, 7]), (-40320, [1, 1, 2, 4, 4, 8]), (-40320, [1, 1, 2, 4, 5, 7]), (-58240, [1, 1, 2, 4, 6, 6]), (-13440, [1, 1, 2, 5, 5, 6]), (-161280, [1, 1, 2, 16]), (-13440, [1, 1, 3, 4, 5, 6]), (-6720, [1, 1, 4, 4, 4, 6]), (-80640, [1, 1, 4, 14]), (-53760, [1, 1, 6, 12]), (-20160, [1, 2, 2, 2, 4, 9]), (-13440, [1, 2, 2, 2, 6, 7]), (-40320, [1, 2, 2, 3, 4, 8]), (-26880, [1, 2, 2, 3, 6, 6]), (-40320, [1, 2, 2, 4, 4, 7])]

def node20Piece30Output_sector0_chunk1 : RawPoly ℕ := [(-80640, [1, 2, 2, 4, 5, 6]), (-161280, [1, 2, 2, 15]), (-20160, [1, 2, 3, 3, 4, 7]), (-13440, [1, 2, 3, 3, 5, 6]), (-76720, [1, 2, 3, 4, 4, 6]), (-20160, [1, 2, 3, 4, 5, 5]), (-161280, [1, 2, 3, 14]), (-20160, [1, 2, 4, 4, 4, 5]), (456960, [1, 2, 4, 13]), (-161280, [1, 2, 5, 12]), (60480, [1, 2, 6, 11]), (-161280, [1, 2, 7, 10]), (-161280, [1, 2, 8, 9]), (-2240, [1, 3, 3, 3, 4, 6]), (-80640, [1, 3, 4, 12]), (-53760, [1, 3, 6, 10]), (-80640, [1, 4, 4, 11]), (-80640, [1, 4, 5, 10]), (-69440, [1, 4, 6, 9]), (-80640, [1, 4, 7, 8]), (-53760, [1, 5, 6, 8]), (-53760, [1, 6, 6, 7]), (-322560, [1, 19]), (-3360, [2, 2, 2, 4, 4, 6])]

def node20Piece30Output_sector0_chunk2 : RawPoly ℕ := [(-3360, [2, 2, 3, 3, 4, 6]), (-40320, [2, 2, 4, 12]), (-26880, [2, 2, 6, 10]), (-40320, [2, 3, 4, 11]), (-26880, [2, 3, 6, 9]), (-40320, [2, 4, 4, 10]), (-40320, [2, 4, 5, 9]), (-55440, [2, 4, 6, 8]), (-20160, [2, 4, 7, 7]), (-26880, [2, 5, 6, 7]), (-13440, [2, 6, 6, 6]), (-161280, [2, 18]), (-13440, [3, 4, 6, 7]), (-13440, [4, 4, 6, 6]), (-6720, [4, 5, 5, 6]), (-80640, [4, 16]), (-53760, [6, 14])]

def node20Piece30Output_sector0 : RawPoly ℕ := [node20Piece30Output_sector0_chunk0, node20Piece30Output_sector0_chunk1, node20Piece30Output_sector0_chunk2].flatten

def node20Piece30Output : SectorVector := [(0, node20Piece30Output_sector0)]

def node20Piece30UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 2, 4, 6])]

def node20Piece30UnitInput_sector0 : RawPoly ℕ := [node20Piece30UnitInput_sector0_chunk0].flatten

def node20Piece30UnitInput : SectorVector := [(0, node20Piece30UnitInput_sector0)]

def node20Piece30UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 2, 4, 4, 6]), (12, [1, 1, 1, 2, 2, 3, 4, 6]), (72, [1, 1, 1, 2, 4, 11]), (48, [1, 1, 1, 2, 6, 9]), (24, [1, 1, 1, 4, 6, 7]), (4, [1, 1, 2, 2, 2, 2, 4, 6]), (144, [1, 1, 2, 2, 4, 10]), (96, [1, 1, 2, 2, 6, 8]), (144, [1, 1, 2, 3, 4, 9]), (96, [1, 1, 2, 3, 6, 7]), (144, [1, 1, 2, 4, 4, 8]), (144, [1, 1, 2, 4, 5, 7]), (208, [1, 1, 2, 4, 6, 6]), (48, [1, 1, 2, 5, 5, 6]), (576, [1, 1, 2, 16]), (48, [1, 1, 3, 4, 5, 6]), (24, [1, 1, 4, 4, 4, 6]), (288, [1, 1, 4, 14]), (192, [1, 1, 6, 12]), (72, [1, 2, 2, 2, 4, 9]), (48, [1, 2, 2, 2, 6, 7]), (144, [1, 2, 2, 3, 4, 8]), (96, [1, 2, 2, 3, 6, 6]), (144, [1, 2, 2, 4, 4, 7])]

def node20Piece30UnitOutput_sector0_chunk1 : RawPoly ℕ := [(288, [1, 2, 2, 4, 5, 6]), (576, [1, 2, 2, 15]), (72, [1, 2, 3, 3, 4, 7]), (48, [1, 2, 3, 3, 5, 6]), (274, [1, 2, 3, 4, 4, 6]), (72, [1, 2, 3, 4, 5, 5]), (576, [1, 2, 3, 14]), (72, [1, 2, 4, 4, 4, 5]), (-1632, [1, 2, 4, 13]), (576, [1, 2, 5, 12]), (-216, [1, 2, 6, 11]), (576, [1, 2, 7, 10]), (576, [1, 2, 8, 9]), (8, [1, 3, 3, 3, 4, 6]), (288, [1, 3, 4, 12]), (192, [1, 3, 6, 10]), (288, [1, 4, 4, 11]), (288, [1, 4, 5, 10]), (248, [1, 4, 6, 9]), (288, [1, 4, 7, 8]), (192, [1, 5, 6, 8]), (192, [1, 6, 6, 7]), (1152, [1, 19]), (12, [2, 2, 2, 4, 4, 6])]

def node20Piece30UnitOutput_sector0_chunk2 : RawPoly ℕ := [(12, [2, 2, 3, 3, 4, 6]), (144, [2, 2, 4, 12]), (96, [2, 2, 6, 10]), (144, [2, 3, 4, 11]), (96, [2, 3, 6, 9]), (144, [2, 4, 4, 10]), (144, [2, 4, 5, 9]), (198, [2, 4, 6, 8]), (72, [2, 4, 7, 7]), (96, [2, 5, 6, 7]), (48, [2, 6, 6, 6]), (576, [2, 18]), (48, [3, 4, 6, 7]), (48, [4, 4, 6, 6]), (24, [4, 5, 5, 6]), (288, [4, 16]), (192, [6, 14])]

def node20Piece30UnitOutput_sector0 : RawPoly ℕ := [node20Piece30UnitOutput_sector0_chunk0, node20Piece30UnitOutput_sector0_chunk1, node20Piece30UnitOutput_sector0_chunk2].flatten

def node20Piece30UnitOutput : SectorVector := [(0, node20Piece30UnitOutput_sector0)]

theorem node20Piece30_check : VectorCertificate (neutralBoundS JR (-4) node20Piece30UnitInput) node20Piece30UnitOutput := by decide +kernel

theorem node20Piece30_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece30Input) = evaluate node20Piece30Output :=
  mode_of_scaled _ _ (-280) node20Piece30UnitInput node20Piece30UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece30_check)

def node20Piece31Input_sector0 : RawPoly ℕ := [(384/5, [1, 2, 5, 5])]

def node20Piece31Input : SectorVector := [(0, node20Piece31Input_sector0)]
def node20Piece31Output_sector0_chunk0 : RawPoly ℕ := [(1536/5, [1, 1, 1, 1, 2, 4, 5, 5]), (4608/5, [1, 1, 1, 2, 2, 3, 5, 5]), (9216, [1, 1, 1, 2, 5, 10]), (9216/5, [1, 1, 1, 5, 5, 7]), (1536/5, [1, 1, 2, 2, 2, 2, 5, 5]), (18432, [1, 1, 2, 2, 5, 9]), (18432, [1, 1, 2, 3, 5, 8]), (18432, [1, 1, 2, 4, 5, 7]), (21504, [1, 1, 2, 5, 5, 6]), (46080, [1, 1, 2, 16]), (18432/5, [1, 1, 3, 5, 5, 5]), (9216/5, [1, 1, 4, 4, 5, 5]), (36864, [1, 1, 5, 13]), (9216, [1, 2, 2, 2, 5, 8]), (18432, [1, 2, 2, 3, 5, 7]), (18432, [1, 2, 2, 4, 5, 6]), (64512/5, [1, 2, 2, 5, 5, 5]), (46080, [1, 2, 2, 15]), (9216, [1, 2, 3, 3, 5, 6]), (123648/5, [1, 2, 3, 4, 5, 5]), (46080, [1, 2, 3, 14]), (3072, [1, 2, 4, 4, 4, 5]), (46080, [1, 2, 4, 13]), (-167424, [1, 2, 5, 12])]

def node20Piece31Output_sector0_chunk1 : RawPoly ℕ := [(46080, [1, 2, 6, 11]), (46080, [1, 2, 7, 10]), (46080, [1, 2, 8, 9]), (3072/5, [1, 3, 3, 3, 5, 5]), (36864, [1, 3, 5, 11]), (36864, [1, 4, 5, 10]), (95232/5, [1, 5, 5, 9]), (36864, [1, 5, 6, 8]), (18432, [1, 5, 7, 7]), (92160, [1, 19]), (4608/5, [2, 2, 2, 4, 5, 5]), (4608/5, [2, 2, 3, 3, 5, 5]), (18432, [2, 2, 5, 11]), (18432, [2, 3, 5, 10]), (18432, [2, 4, 5, 9]), (76032/5, [2, 5, 5, 8]), (18432, [2, 5, 6, 7]), (46080, [2, 18]), (18432/5, [3, 5, 5, 7]), (18432/5, [4, 5, 5, 6]), (9216/5, [5, 5, 5, 5]), (36864, [5, 15])]

def node20Piece31Output_sector0 : RawPoly ℕ := [node20Piece31Output_sector0_chunk0, node20Piece31Output_sector0_chunk1].flatten

def node20Piece31Output : SectorVector := [(0, node20Piece31Output_sector0)]

def node20Piece31UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 2, 5, 5])]

def node20Piece31UnitInput_sector0 : RawPoly ℕ := [node20Piece31UnitInput_sector0_chunk0].flatten

def node20Piece31UnitInput : SectorVector := [(0, node20Piece31UnitInput_sector0)]

def node20Piece31UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 2, 4, 5, 5]), (12, [1, 1, 1, 2, 2, 3, 5, 5]), (120, [1, 1, 1, 2, 5, 10]), (24, [1, 1, 1, 5, 5, 7]), (4, [1, 1, 2, 2, 2, 2, 5, 5]), (240, [1, 1, 2, 2, 5, 9]), (240, [1, 1, 2, 3, 5, 8]), (240, [1, 1, 2, 4, 5, 7]), (280, [1, 1, 2, 5, 5, 6]), (600, [1, 1, 2, 16]), (48, [1, 1, 3, 5, 5, 5]), (24, [1, 1, 4, 4, 5, 5]), (480, [1, 1, 5, 13]), (120, [1, 2, 2, 2, 5, 8]), (240, [1, 2, 2, 3, 5, 7]), (240, [1, 2, 2, 4, 5, 6]), (168, [1, 2, 2, 5, 5, 5]), (600, [1, 2, 2, 15]), (120, [1, 2, 3, 3, 5, 6]), (322, [1, 2, 3, 4, 5, 5]), (600, [1, 2, 3, 14]), (40, [1, 2, 4, 4, 4, 5]), (600, [1, 2, 4, 13]), (-2180, [1, 2, 5, 12])]

def node20Piece31UnitOutput_sector0_chunk1 : RawPoly ℕ := [(600, [1, 2, 6, 11]), (600, [1, 2, 7, 10]), (600, [1, 2, 8, 9]), (8, [1, 3, 3, 3, 5, 5]), (480, [1, 3, 5, 11]), (480, [1, 4, 5, 10]), (248, [1, 5, 5, 9]), (480, [1, 5, 6, 8]), (240, [1, 5, 7, 7]), (1200, [1, 19]), (12, [2, 2, 2, 4, 5, 5]), (12, [2, 2, 3, 3, 5, 5]), (240, [2, 2, 5, 11]), (240, [2, 3, 5, 10]), (240, [2, 4, 5, 9]), (198, [2, 5, 5, 8]), (240, [2, 5, 6, 7]), (600, [2, 18]), (48, [3, 5, 5, 7]), (48, [4, 5, 5, 6]), (24, [5, 5, 5, 5]), (480, [5, 15])]

def node20Piece31UnitOutput_sector0 : RawPoly ℕ := [node20Piece31UnitOutput_sector0_chunk0, node20Piece31UnitOutput_sector0_chunk1].flatten

def node20Piece31UnitOutput : SectorVector := [(0, node20Piece31UnitOutput_sector0)]

theorem node20Piece31_check : VectorCertificate (neutralBoundS JR (-4) node20Piece31UnitInput) node20Piece31UnitOutput := by decide +kernel

theorem node20Piece31_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece31Input) = evaluate node20Piece31Output :=
  mode_of_scaled _ _ (384/5) node20Piece31UnitInput node20Piece31UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece31_check)

end VOA.Classification.COne.OrbC2h
