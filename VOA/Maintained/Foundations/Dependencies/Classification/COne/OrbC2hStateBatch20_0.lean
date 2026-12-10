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

def node20Piece0Input_sector0 : RawPoly ℕ := [(2048/1485, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2])]

def node20Piece0Input : SectorVector := [(0, node20Piece0Input_sector0)]
def node20Piece0Output_sector0 : RawPoly ℕ := [(8192/1485, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4]), (8192/495, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3]), (16384/495, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7]), (8192/1485, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2]), (65536/297, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 6]), (32768/495, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5]), (16384/495, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4]), (65536/165, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 5]), (659456/1485, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 4]), (16384/1485, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3]), (507904/1485, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9]), (8192/45, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 4]), (8192/45, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3]), (53248/45, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 8]), (32768/45, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7]), (32768/45, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 6]), (16384/45, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5]), (16384/9, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 7]), (16384/9, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 6]), (16384/9, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4, 5]), (32768/9, [1, 1, 1, 1, 1, 1, 1, 1, 1, 11]), (16384/3, [1, 1, 1, 1, 1, 1, 1, 1, 2, 10])]

def node20Piece0Output : SectorVector := [(0, node20Piece0Output_sector0)]

def node20Piece0UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2])]

def node20Piece0UnitInput_sector0 : RawPoly ℕ := [node20Piece0UnitInput_sector0_chunk0].flatten

def node20Piece0UnitInput : SectorVector := [(0, node20Piece0UnitInput_sector0)]

def node20Piece0UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4]), (12, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3]), (24, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7]), (4, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2]), (160, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 6]), (48, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5]), (24, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4]), (288, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 5]), (322, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 4]), (8, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3]), (248, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9]), (132, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 4]), (132, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3]), (858, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 8]), (528, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7]), (528, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 6]), (264, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5]), (1320, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 7]), (1320, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 6]), (1320, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4, 5]), (2640, [1, 1, 1, 1, 1, 1, 1, 1, 1, 11]), (3960, [1, 1, 1, 1, 1, 1, 1, 1, 2, 10])]

def node20Piece0UnitOutput_sector0 : RawPoly ℕ := [node20Piece0UnitOutput_sector0_chunk0].flatten

def node20Piece0UnitOutput : SectorVector := [(0, node20Piece0UnitOutput_sector0)]

theorem node20Piece0_check : VectorCertificate (neutralBoundS JR (-4) node20Piece0UnitInput) node20Piece0UnitOutput := by decide +kernel

theorem node20Piece0_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece0Input) = evaluate node20Piece0Output :=
  mode_of_scaled _ _ (2048/1485) node20Piece0UnitInput node20Piece0UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece0_check)

def node20Piece1Input_sector0 : RawPoly ℕ := [(2144/189, [1, 1, 1, 1, 1, 1, 1, 1, 1, 4])]

def node20Piece1Input : SectorVector := [(0, node20Piece1Input_sector0)]
def node20Piece1Output_sector0_chunk0 : RawPoly ℕ := [(8576/189, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4]), (8576/63, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 4]), (34304/63, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9]), (8576/189, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 4]), (68608/63, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 8]), (68608/63, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7]), (394496/189, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 6]), (34304/63, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5]), (34304/63, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 7]), (68608/63, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 6]), (222976/63, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4, 5]), (34304/63, [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5]), (587456/189, [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 4, 4]), (-17152/7, [1, 1, 1, 1, 1, 1, 1, 1, 1, 11]), (8576/7, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 4, 4]), (8576/7, [1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 3, 4]), (68608/7, [1, 1, 1, 1, 1, 1, 1, 1, 2, 10]), (68608/7, [1, 1, 1, 1, 1, 1, 1, 1, 3, 9]), (72896/7, [1, 1, 1, 1, 1, 1, 1, 1, 4, 8]), (68608/7, [1, 1, 1, 1, 1, 1, 1, 1, 5, 7]), (34304/7, [1, 1, 1, 1, 1, 1, 1, 1, 6, 6]), (68608/7, [1, 1, 1, 1, 1, 1, 1, 2, 4, 7]), (68608/7, [1, 1, 1, 1, 1, 1, 1, 3, 4, 6]), (68608/7, [1, 1, 1, 1, 1, 1, 1, 4, 4, 5])]

def node20Piece1Output_sector0_chunk1 : RawPoly ℕ := [(274432/7, [1, 1, 1, 1, 1, 1, 1, 13]), (68608/3, [1, 1, 1, 1, 1, 1, 4, 10])]

def node20Piece1Output_sector0 : RawPoly ℕ := [node20Piece1Output_sector0_chunk0, node20Piece1Output_sector0_chunk1].flatten

def node20Piece1Output : SectorVector := [(0, node20Piece1Output_sector0)]

def node20Piece1UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 1, 1, 1, 1, 1, 1, 4])]

def node20Piece1UnitInput_sector0 : RawPoly ℕ := [node20Piece1UnitInput_sector0_chunk0].flatten

def node20Piece1UnitInput : SectorVector := [(0, node20Piece1UnitInput_sector0)]

def node20Piece1UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4]), (12, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 4]), (48, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9]), (4, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 4]), (96, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 8]), (96, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7]), (184, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 6]), (48, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5]), (48, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 7]), (96, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 6]), (312, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4, 5]), (48, [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5]), (274, [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 4, 4]), (-216, [1, 1, 1, 1, 1, 1, 1, 1, 1, 11]), (108, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 4, 4]), (108, [1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 3, 4]), (864, [1, 1, 1, 1, 1, 1, 1, 1, 2, 10]), (864, [1, 1, 1, 1, 1, 1, 1, 1, 3, 9]), (918, [1, 1, 1, 1, 1, 1, 1, 1, 4, 8]), (864, [1, 1, 1, 1, 1, 1, 1, 1, 5, 7]), (432, [1, 1, 1, 1, 1, 1, 1, 1, 6, 6]), (864, [1, 1, 1, 1, 1, 1, 1, 2, 4, 7]), (864, [1, 1, 1, 1, 1, 1, 1, 3, 4, 6]), (864, [1, 1, 1, 1, 1, 1, 1, 4, 4, 5])]

def node20Piece1UnitOutput_sector0_chunk1 : RawPoly ℕ := [(3456, [1, 1, 1, 1, 1, 1, 1, 13]), (2016, [1, 1, 1, 1, 1, 1, 4, 10])]

def node20Piece1UnitOutput_sector0 : RawPoly ℕ := [node20Piece1UnitOutput_sector0_chunk0, node20Piece1UnitOutput_sector0_chunk1].flatten

def node20Piece1UnitOutput : SectorVector := [(0, node20Piece1UnitOutput_sector0)]

theorem node20Piece1_check : VectorCertificate (neutralBoundS JR (-4) node20Piece1UnitInput) node20Piece1UnitOutput := by decide +kernel

theorem node20Piece1_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece1Input) = evaluate node20Piece1Output :=
  mode_of_scaled _ _ (2144/189) node20Piece1UnitInput node20Piece1UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece1_check)

def node20Piece2Input_sector0 : RawPoly ℕ := [(512/63, [1, 1, 1, 1, 1, 1, 1, 1, 2, 3])]

def node20Piece2Input : SectorVector := [(0, node20Piece2Input_sector0)]
def node20Piece2Output_sector0_chunk0 : RawPoly ℕ := [(2048/63, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 4]), (2048/21, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3]), (2048/7, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 8]), (4096/21, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7]), (2048/63, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3]), (4096/7, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 7]), (14336/9, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 6]), (4096/7, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4, 5]), (8192/21, [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5]), (4096/21, [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 4, 4]), (8192/7, [1, 1, 1, 1, 1, 1, 1, 1, 1, 11]), (2048/7, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 6]), (16384/7, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 5]), (2048/7, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 4, 4]), (146432/63, [1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 3, 4]), (20480/21, [1, 1, 1, 1, 1, 1, 1, 1, 2, 10]), (4096/63, [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3]), (126976/63, [1, 1, 1, 1, 1, 1, 1, 1, 3, 9]), (8192/7, [1, 1, 1, 1, 1, 1, 1, 1, 4, 8]), (8192/7, [1, 1, 1, 1, 1, 1, 1, 1, 5, 7]), (4096/7, [1, 1, 1, 1, 1, 1, 1, 1, 6, 6]), (16384/21, [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 4]), (16384/21, [1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 3]), (32768/7, [1, 1, 1, 1, 1, 1, 1, 2, 2, 9])]

def node20Piece2Output_sector0_chunk1 : RawPoly ℕ := [(155648/21, [1, 1, 1, 1, 1, 1, 1, 2, 3, 8]), (32768/7, [1, 1, 1, 1, 1, 1, 1, 2, 4, 7]), (32768/7, [1, 1, 1, 1, 1, 1, 1, 2, 5, 6]), (65536/21, [1, 1, 1, 1, 1, 1, 1, 3, 3, 7]), (65536/21, [1, 1, 1, 1, 1, 1, 1, 3, 4, 6]), (32768/21, [1, 1, 1, 1, 1, 1, 1, 3, 5, 5]), (65536/7, [1, 1, 1, 1, 1, 1, 1, 13]), (16384/3, [1, 1, 1, 1, 1, 1, 2, 2, 3, 7]), (16384/3, [1, 1, 1, 1, 1, 1, 2, 3, 3, 6]), (16384/3, [1, 1, 1, 1, 1, 1, 2, 3, 4, 5]), (16384, [1, 1, 1, 1, 1, 1, 2, 12]), (32768/3, [1, 1, 1, 1, 1, 1, 3, 11]), (32768/3, [1, 1, 1, 1, 1, 2, 3, 10])]

def node20Piece2Output_sector0 : RawPoly ℕ := [node20Piece2Output_sector0_chunk0, node20Piece2Output_sector0_chunk1].flatten

def node20Piece2Output : SectorVector := [(0, node20Piece2Output_sector0)]

def node20Piece2UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 1, 1, 1, 1, 1, 2, 3])]

def node20Piece2UnitInput_sector0 : RawPoly ℕ := [node20Piece2UnitInput_sector0_chunk0].flatten

def node20Piece2UnitInput : SectorVector := [(0, node20Piece2UnitInput_sector0)]

def node20Piece2UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 4]), (12, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3]), (36, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 8]), (24, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7]), (4, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3]), (72, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 7]), (196, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 6]), (72, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4, 5]), (48, [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5]), (24, [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 4, 4]), (144, [1, 1, 1, 1, 1, 1, 1, 1, 1, 11]), (36, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 6]), (288, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 5]), (36, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 4, 4]), (286, [1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 3, 4]), (120, [1, 1, 1, 1, 1, 1, 1, 1, 2, 10]), (8, [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3]), (248, [1, 1, 1, 1, 1, 1, 1, 1, 3, 9]), (144, [1, 1, 1, 1, 1, 1, 1, 1, 4, 8]), (144, [1, 1, 1, 1, 1, 1, 1, 1, 5, 7]), (72, [1, 1, 1, 1, 1, 1, 1, 1, 6, 6]), (96, [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 4]), (96, [1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 3]), (576, [1, 1, 1, 1, 1, 1, 1, 2, 2, 9])]

def node20Piece2UnitOutput_sector0_chunk1 : RawPoly ℕ := [(912, [1, 1, 1, 1, 1, 1, 1, 2, 3, 8]), (576, [1, 1, 1, 1, 1, 1, 1, 2, 4, 7]), (576, [1, 1, 1, 1, 1, 1, 1, 2, 5, 6]), (384, [1, 1, 1, 1, 1, 1, 1, 3, 3, 7]), (384, [1, 1, 1, 1, 1, 1, 1, 3, 4, 6]), (192, [1, 1, 1, 1, 1, 1, 1, 3, 5, 5]), (1152, [1, 1, 1, 1, 1, 1, 1, 13]), (672, [1, 1, 1, 1, 1, 1, 2, 2, 3, 7]), (672, [1, 1, 1, 1, 1, 1, 2, 3, 3, 6]), (672, [1, 1, 1, 1, 1, 1, 2, 3, 4, 5]), (2016, [1, 1, 1, 1, 1, 1, 2, 12]), (1344, [1, 1, 1, 1, 1, 1, 3, 11]), (1344, [1, 1, 1, 1, 1, 2, 3, 10])]

def node20Piece2UnitOutput_sector0 : RawPoly ℕ := [node20Piece2UnitOutput_sector0_chunk0, node20Piece2UnitOutput_sector0_chunk1].flatten

def node20Piece2UnitOutput : SectorVector := [(0, node20Piece2UnitOutput_sector0)]

theorem node20Piece2_check : VectorCertificate (neutralBoundS JR (-4) node20Piece2UnitInput) node20Piece2UnitOutput := by decide +kernel

theorem node20Piece2_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece2Input) = evaluate node20Piece2Output :=
  mode_of_scaled _ _ (512/63) node20Piece2UnitInput node20Piece2UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece2_check)

def node20Piece3Input_sector0 : RawPoly ℕ := [(96/7, [1, 1, 1, 1, 1, 1, 1, 2, 2, 2])]

def node20Piece3Input : SectorVector := [(0, node20Piece3Input_sector0)]
def node20Piece3Output_sector0_chunk0 : RawPoly ℕ := [(384/7, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 4]), (1152/7, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3]), (6912/7, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 7]), (384/7, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]), (19968/7, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 6]), (13824/7, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 5]), (6912/7, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 4, 4]), (27648/7, [1, 1, 1, 1, 1, 1, 1, 1, 2, 10]), (23040/7, [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 5]), (4416, [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 4]), (2304/7, [1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 3]), (43776/7, [1, 1, 1, 1, 1, 1, 1, 2, 2, 9]), (27648/7, [1, 1, 1, 1, 1, 1, 1, 2, 3, 8]), (27648/7, [1, 1, 1, 1, 1, 1, 1, 2, 4, 7]), (27648/7, [1, 1, 1, 1, 1, 1, 1, 2, 5, 6]), (18432/7, [1, 1, 1, 1, 1, 1, 1, 13]), (1152, [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 4]), (1152, [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3]), (12096, [1, 1, 1, 1, 1, 1, 2, 2, 2, 8]), (13824, [1, 1, 1, 1, 1, 1, 2, 2, 3, 7]), (13824, [1, 1, 1, 1, 1, 1, 2, 2, 4, 6]), (6912, [1, 1, 1, 1, 1, 1, 2, 2, 5, 5]), (27648, [1, 1, 1, 1, 1, 1, 2, 12]), (6912, [1, 1, 1, 1, 1, 2, 2, 2, 2, 7])]

def node20Piece3Output_sector0_chunk1 : RawPoly ℕ := [(6912, [1, 1, 1, 1, 1, 2, 2, 2, 3, 6]), (6912, [1, 1, 1, 1, 1, 2, 2, 2, 4, 5]), (41472, [1, 1, 1, 1, 1, 2, 2, 11]), (11520, [1, 1, 1, 1, 2, 2, 2, 10])]

def node20Piece3Output_sector0 : RawPoly ℕ := [node20Piece3Output_sector0_chunk0, node20Piece3Output_sector0_chunk1].flatten

def node20Piece3Output : SectorVector := [(0, node20Piece3Output_sector0)]

def node20Piece3UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 1, 1, 1, 1, 2, 2, 2])]

def node20Piece3UnitInput_sector0 : RawPoly ℕ := [node20Piece3UnitInput_sector0_chunk0].flatten

def node20Piece3UnitInput : SectorVector := [(0, node20Piece3UnitInput_sector0)]

def node20Piece3UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 4]), (12, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3]), (72, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 7]), (4, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]), (208, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 6]), (144, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 5]), (72, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 4, 4]), (288, [1, 1, 1, 1, 1, 1, 1, 1, 2, 10]), (240, [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 5]), (322, [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 4]), (24, [1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 3]), (456, [1, 1, 1, 1, 1, 1, 1, 2, 2, 9]), (288, [1, 1, 1, 1, 1, 1, 1, 2, 3, 8]), (288, [1, 1, 1, 1, 1, 1, 1, 2, 4, 7]), (288, [1, 1, 1, 1, 1, 1, 1, 2, 5, 6]), (192, [1, 1, 1, 1, 1, 1, 1, 13]), (84, [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 4]), (84, [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3]), (882, [1, 1, 1, 1, 1, 1, 2, 2, 2, 8]), (1008, [1, 1, 1, 1, 1, 1, 2, 2, 3, 7]), (1008, [1, 1, 1, 1, 1, 1, 2, 2, 4, 6]), (504, [1, 1, 1, 1, 1, 1, 2, 2, 5, 5]), (2016, [1, 1, 1, 1, 1, 1, 2, 12]), (504, [1, 1, 1, 1, 1, 2, 2, 2, 2, 7])]

def node20Piece3UnitOutput_sector0_chunk1 : RawPoly ℕ := [(504, [1, 1, 1, 1, 1, 2, 2, 2, 3, 6]), (504, [1, 1, 1, 1, 1, 2, 2, 2, 4, 5]), (3024, [1, 1, 1, 1, 1, 2, 2, 11]), (840, [1, 1, 1, 1, 2, 2, 2, 10])]

def node20Piece3UnitOutput_sector0 : RawPoly ℕ := [node20Piece3UnitOutput_sector0_chunk0, node20Piece3UnitOutput_sector0_chunk1].flatten

def node20Piece3UnitOutput : SectorVector := [(0, node20Piece3UnitOutput_sector0)]

theorem node20Piece3_check : VectorCertificate (neutralBoundS JR (-4) node20Piece3UnitInput) node20Piece3UnitOutput := by decide +kernel

theorem node20Piece3_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece3Input) = evaluate node20Piece3Output :=
  mode_of_scaled _ _ (96/7) node20Piece3UnitInput node20Piece3UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece3_check)

def node20Piece4Input_sector0 : RawPoly ℕ := [(32/3, [1, 1, 1, 1, 1, 1, 1, 6])]

def node20Piece4Input : SectorVector := [(0, node20Piece4Input_sector0)]
def node20Piece4Output_sector0_chunk0 : RawPoly ℕ := [(128/3, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 6]), (128, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 6]), (768, [1, 1, 1, 1, 1, 1, 1, 1, 1, 11]), (128/3, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 6]), (1536, [1, 1, 1, 1, 1, 1, 1, 1, 2, 10]), (1536, [1, 1, 1, 1, 1, 1, 1, 1, 3, 9]), (1536, [1, 1, 1, 1, 1, 1, 1, 1, 4, 8]), (1536, [1, 1, 1, 1, 1, 1, 1, 1, 5, 7]), (4352/3, [1, 1, 1, 1, 1, 1, 1, 1, 6, 6]), (768, [1, 1, 1, 1, 1, 1, 1, 2, 2, 9]), (1536, [1, 1, 1, 1, 1, 1, 1, 2, 3, 8]), (1536, [1, 1, 1, 1, 1, 1, 1, 2, 4, 7]), (3328, [1, 1, 1, 1, 1, 1, 1, 2, 5, 6]), (768, [1, 1, 1, 1, 1, 1, 1, 3, 3, 7]), (10304/3, [1, 1, 1, 1, 1, 1, 1, 3, 4, 6]), (768, [1, 1, 1, 1, 1, 1, 1, 3, 5, 5]), (768, [1, 1, 1, 1, 1, 1, 1, 4, 4, 5]), (-17408, [1, 1, 1, 1, 1, 1, 1, 13]), (896, [1, 1, 1, 1, 1, 1, 2, 2, 4, 6]), (896, [1, 1, 1, 1, 1, 1, 2, 3, 3, 6]), (10752, [1, 1, 1, 1, 1, 1, 2, 12]), (10752, [1, 1, 1, 1, 1, 1, 3, 11]), (10752, [1, 1, 1, 1, 1, 1, 4, 10]), (10752, [1, 1, 1, 1, 1, 1, 5, 9])]

def node20Piece4Output_sector0_chunk1 : RawPoly ℕ := [(9408, [1, 1, 1, 1, 1, 1, 6, 8]), (5376, [1, 1, 1, 1, 1, 1, 7, 7]), (5376, [1, 1, 1, 1, 1, 2, 6, 7]), (5376, [1, 1, 1, 1, 1, 3, 6, 6]), (5376, [1, 1, 1, 1, 1, 4, 5, 6]), (32256, [1, 1, 1, 1, 1, 15]), (8960, [1, 1, 1, 1, 6, 10])]

def node20Piece4Output_sector0 : RawPoly ℕ := [node20Piece4Output_sector0_chunk0, node20Piece4Output_sector0_chunk1].flatten

def node20Piece4Output : SectorVector := [(0, node20Piece4Output_sector0)]

def node20Piece4UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 1, 1, 1, 1, 6])]

def node20Piece4UnitInput_sector0 : RawPoly ℕ := [node20Piece4UnitInput_sector0_chunk0].flatten

def node20Piece4UnitInput : SectorVector := [(0, node20Piece4UnitInput_sector0)]

def node20Piece4UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 6]), (12, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 6]), (72, [1, 1, 1, 1, 1, 1, 1, 1, 1, 11]), (4, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 6]), (144, [1, 1, 1, 1, 1, 1, 1, 1, 2, 10]), (144, [1, 1, 1, 1, 1, 1, 1, 1, 3, 9]), (144, [1, 1, 1, 1, 1, 1, 1, 1, 4, 8]), (144, [1, 1, 1, 1, 1, 1, 1, 1, 5, 7]), (136, [1, 1, 1, 1, 1, 1, 1, 1, 6, 6]), (72, [1, 1, 1, 1, 1, 1, 1, 2, 2, 9]), (144, [1, 1, 1, 1, 1, 1, 1, 2, 3, 8]), (144, [1, 1, 1, 1, 1, 1, 1, 2, 4, 7]), (312, [1, 1, 1, 1, 1, 1, 1, 2, 5, 6]), (72, [1, 1, 1, 1, 1, 1, 1, 3, 3, 7]), (322, [1, 1, 1, 1, 1, 1, 1, 3, 4, 6]), (72, [1, 1, 1, 1, 1, 1, 1, 3, 5, 5]), (72, [1, 1, 1, 1, 1, 1, 1, 4, 4, 5]), (-1632, [1, 1, 1, 1, 1, 1, 1, 13]), (84, [1, 1, 1, 1, 1, 1, 2, 2, 4, 6]), (84, [1, 1, 1, 1, 1, 1, 2, 3, 3, 6]), (1008, [1, 1, 1, 1, 1, 1, 2, 12]), (1008, [1, 1, 1, 1, 1, 1, 3, 11]), (1008, [1, 1, 1, 1, 1, 1, 4, 10]), (1008, [1, 1, 1, 1, 1, 1, 5, 9])]

def node20Piece4UnitOutput_sector0_chunk1 : RawPoly ℕ := [(882, [1, 1, 1, 1, 1, 1, 6, 8]), (504, [1, 1, 1, 1, 1, 1, 7, 7]), (504, [1, 1, 1, 1, 1, 2, 6, 7]), (504, [1, 1, 1, 1, 1, 3, 6, 6]), (504, [1, 1, 1, 1, 1, 4, 5, 6]), (3024, [1, 1, 1, 1, 1, 15]), (840, [1, 1, 1, 1, 6, 10])]

def node20Piece4UnitOutput_sector0 : RawPoly ℕ := [node20Piece4UnitOutput_sector0_chunk0, node20Piece4UnitOutput_sector0_chunk1].flatten

def node20Piece4UnitOutput : SectorVector := [(0, node20Piece4UnitOutput_sector0)]

theorem node20Piece4_check : VectorCertificate (neutralBoundS JR (-4) node20Piece4UnitInput) node20Piece4UnitOutput := by decide +kernel

theorem node20Piece4_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece4Input) = evaluate node20Piece4Output :=
  mode_of_scaled _ _ (32/3) node20Piece4UnitInput node20Piece4UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece4_check)

def node20Piece5Input_sector0 : RawPoly ℕ := [(704/15, [1, 1, 1, 1, 1, 1, 2, 5])]

def node20Piece5Input : SectorVector := [(0, node20Piece5Input_sector0)]
def node20Piece5Output_sector0_chunk0 : RawPoly ℕ := [(2816/15, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4, 5]), (2816/5, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 5]), (2816, [1, 1, 1, 1, 1, 1, 1, 1, 2, 10]), (5632/5, [1, 1, 1, 1, 1, 1, 1, 1, 5, 7]), (2816/15, [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 5]), (5632, [1, 1, 1, 1, 1, 1, 1, 2, 2, 9]), (5632, [1, 1, 1, 1, 1, 1, 1, 2, 3, 8]), (5632, [1, 1, 1, 1, 1, 1, 1, 2, 4, 7]), (30976/3, [1, 1, 1, 1, 1, 1, 1, 2, 5, 6]), (11264/5, [1, 1, 1, 1, 1, 1, 1, 3, 5, 5]), (5632/5, [1, 1, 1, 1, 1, 1, 1, 4, 4, 5]), (11264, [1, 1, 1, 1, 1, 1, 1, 13]), (2816, [1, 1, 1, 1, 1, 1, 2, 2, 2, 8]), (5632, [1, 1, 1, 1, 1, 1, 2, 2, 3, 7]), (5632, [1, 1, 1, 1, 1, 1, 2, 2, 4, 6]), (53504/5, [1, 1, 1, 1, 1, 1, 2, 2, 5, 5]), (2816, [1, 1, 1, 1, 1, 1, 2, 3, 3, 6]), (226688/15, [1, 1, 1, 1, 1, 1, 2, 3, 4, 5]), (2816/3, [1, 1, 1, 1, 1, 1, 2, 4, 4, 4]), (-111232/3, [1, 1, 1, 1, 1, 1, 2, 12]), (5632/15, [1, 1, 1, 1, 1, 1, 3, 3, 3, 5]), (11264, [1, 1, 1, 1, 1, 1, 3, 11]), (11264, [1, 1, 1, 1, 1, 1, 4, 10]), (174592/15, [1, 1, 1, 1, 1, 1, 5, 9])]

def node20Piece5Output_sector0_chunk1 : RawPoly ℕ := [(11264, [1, 1, 1, 1, 1, 1, 6, 8]), (5632, [1, 1, 1, 1, 1, 1, 7, 7]), (16896/5, [1, 1, 1, 1, 1, 2, 2, 2, 4, 5]), (16896/5, [1, 1, 1, 1, 1, 2, 2, 3, 3, 5]), (33792, [1, 1, 1, 1, 1, 2, 2, 11]), (33792, [1, 1, 1, 1, 1, 2, 3, 10]), (33792, [1, 1, 1, 1, 1, 2, 4, 9]), (194304/5, [1, 1, 1, 1, 1, 2, 5, 8]), (33792, [1, 1, 1, 1, 1, 2, 6, 7]), (67584/5, [1, 1, 1, 1, 1, 3, 5, 7]), (67584/5, [1, 1, 1, 1, 1, 4, 5, 6]), (33792/5, [1, 1, 1, 1, 1, 5, 5, 5]), (67584, [1, 1, 1, 1, 1, 15]), (16896, [1, 1, 1, 1, 2, 2, 5, 7]), (16896, [1, 1, 1, 1, 2, 3, 5, 6]), (16896, [1, 1, 1, 1, 2, 4, 5, 5]), (84480, [1, 1, 1, 1, 2, 14]), (33792, [1, 1, 1, 1, 5, 11]), (22528, [1, 1, 1, 2, 5, 10])]

def node20Piece5Output_sector0 : RawPoly ℕ := [node20Piece5Output_sector0_chunk0, node20Piece5Output_sector0_chunk1].flatten

def node20Piece5Output : SectorVector := [(0, node20Piece5Output_sector0)]

def node20Piece5UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 1, 1, 1, 2, 5])]

def node20Piece5UnitInput_sector0 : RawPoly ℕ := [node20Piece5UnitInput_sector0_chunk0].flatten

def node20Piece5UnitInput : SectorVector := [(0, node20Piece5UnitInput_sector0)]

def node20Piece5UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4, 5]), (12, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 5]), (60, [1, 1, 1, 1, 1, 1, 1, 1, 2, 10]), (24, [1, 1, 1, 1, 1, 1, 1, 1, 5, 7]), (4, [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 5]), (120, [1, 1, 1, 1, 1, 1, 1, 2, 2, 9]), (120, [1, 1, 1, 1, 1, 1, 1, 2, 3, 8]), (120, [1, 1, 1, 1, 1, 1, 1, 2, 4, 7]), (220, [1, 1, 1, 1, 1, 1, 1, 2, 5, 6]), (48, [1, 1, 1, 1, 1, 1, 1, 3, 5, 5]), (24, [1, 1, 1, 1, 1, 1, 1, 4, 4, 5]), (240, [1, 1, 1, 1, 1, 1, 1, 13]), (60, [1, 1, 1, 1, 1, 1, 2, 2, 2, 8]), (120, [1, 1, 1, 1, 1, 1, 2, 2, 3, 7]), (120, [1, 1, 1, 1, 1, 1, 2, 2, 4, 6]), (228, [1, 1, 1, 1, 1, 1, 2, 2, 5, 5]), (60, [1, 1, 1, 1, 1, 1, 2, 3, 3, 6]), (322, [1, 1, 1, 1, 1, 1, 2, 3, 4, 5]), (20, [1, 1, 1, 1, 1, 1, 2, 4, 4, 4]), (-790, [1, 1, 1, 1, 1, 1, 2, 12]), (8, [1, 1, 1, 1, 1, 1, 3, 3, 3, 5]), (240, [1, 1, 1, 1, 1, 1, 3, 11]), (240, [1, 1, 1, 1, 1, 1, 4, 10]), (248, [1, 1, 1, 1, 1, 1, 5, 9])]

def node20Piece5UnitOutput_sector0_chunk1 : RawPoly ℕ := [(240, [1, 1, 1, 1, 1, 1, 6, 8]), (120, [1, 1, 1, 1, 1, 1, 7, 7]), (72, [1, 1, 1, 1, 1, 2, 2, 2, 4, 5]), (72, [1, 1, 1, 1, 1, 2, 2, 3, 3, 5]), (720, [1, 1, 1, 1, 1, 2, 2, 11]), (720, [1, 1, 1, 1, 1, 2, 3, 10]), (720, [1, 1, 1, 1, 1, 2, 4, 9]), (828, [1, 1, 1, 1, 1, 2, 5, 8]), (720, [1, 1, 1, 1, 1, 2, 6, 7]), (288, [1, 1, 1, 1, 1, 3, 5, 7]), (288, [1, 1, 1, 1, 1, 4, 5, 6]), (144, [1, 1, 1, 1, 1, 5, 5, 5]), (1440, [1, 1, 1, 1, 1, 15]), (360, [1, 1, 1, 1, 2, 2, 5, 7]), (360, [1, 1, 1, 1, 2, 3, 5, 6]), (360, [1, 1, 1, 1, 2, 4, 5, 5]), (1800, [1, 1, 1, 1, 2, 14]), (720, [1, 1, 1, 1, 5, 11]), (480, [1, 1, 1, 2, 5, 10])]

def node20Piece5UnitOutput_sector0 : RawPoly ℕ := [node20Piece5UnitOutput_sector0_chunk0, node20Piece5UnitOutput_sector0_chunk1].flatten

def node20Piece5UnitOutput : SectorVector := [(0, node20Piece5UnitOutput_sector0)]

theorem node20Piece5_check : VectorCertificate (neutralBoundS JR (-4) node20Piece5UnitInput) node20Piece5UnitOutput := by decide +kernel

theorem node20Piece5_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece5Input) = evaluate node20Piece5Output :=
  mode_of_scaled _ _ (704/15) node20Piece5UnitInput node20Piece5UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece5_check)

def node20Piece6Input_sector0 : RawPoly ℕ := [(-1120/9, [1, 1, 1, 1, 1, 1, 3, 4])]

def node20Piece6Input : SectorVector := [(0, node20Piece6Input_sector0)]
def node20Piece6Output_sector0_chunk0 : RawPoly ℕ := [(-4480/9, [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 4, 4]), (-4480/3, [1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 3, 4]), (-17920/3, [1, 1, 1, 1, 1, 1, 1, 1, 3, 9]), (-4480, [1, 1, 1, 1, 1, 1, 1, 1, 4, 8]), (-4480/9, [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 4]), (-35840/3, [1, 1, 1, 1, 1, 1, 1, 2, 3, 8]), (-8960, [1, 1, 1, 1, 1, 1, 1, 2, 4, 7]), (-35840/3, [1, 1, 1, 1, 1, 1, 1, 3, 3, 7]), (-246400/9, [1, 1, 1, 1, 1, 1, 1, 3, 4, 6]), (-17920/3, [1, 1, 1, 1, 1, 1, 1, 3, 5, 5]), (-8960, [1, 1, 1, 1, 1, 1, 1, 4, 4, 5]), (-35840, [1, 1, 1, 1, 1, 1, 1, 13]), (-17920/3, [1, 1, 1, 1, 1, 1, 2, 2, 3, 7]), (-4480, [1, 1, 1, 1, 1, 1, 2, 2, 4, 6]), (-35840/3, [1, 1, 1, 1, 1, 1, 2, 3, 3, 6]), (-116480/3, [1, 1, 1, 1, 1, 1, 2, 3, 4, 5]), (-4480, [1, 1, 1, 1, 1, 1, 2, 4, 4, 4]), (-35840, [1, 1, 1, 1, 1, 1, 2, 12]), (-17920/3, [1, 1, 1, 1, 1, 1, 3, 3, 3, 5]), (-266560/9, [1, 1, 1, 1, 1, 1, 3, 3, 4, 4]), (26880, [1, 1, 1, 1, 1, 1, 3, 11]), (-44800/3, [1, 1, 1, 1, 1, 1, 4, 10]), (-35840, [1, 1, 1, 1, 1, 1, 5, 9]), (-35840, [1, 1, 1, 1, 1, 1, 6, 8])]

def node20Piece6Output_sector0_chunk1 : RawPoly ℕ := [(-17920, [1, 1, 1, 1, 1, 1, 7, 7]), (-8960, [1, 1, 1, 1, 1, 2, 2, 3, 4, 4]), (-8960, [1, 1, 1, 1, 1, 2, 3, 3, 3, 4]), (-71680, [1, 1, 1, 1, 1, 2, 3, 10]), (-53760, [1, 1, 1, 1, 1, 2, 4, 9]), (-71680, [1, 1, 1, 1, 1, 3, 3, 9]), (-103040, [1, 1, 1, 1, 1, 3, 4, 8]), (-71680, [1, 1, 1, 1, 1, 3, 5, 7]), (-35840, [1, 1, 1, 1, 1, 3, 6, 6]), (-53760, [1, 1, 1, 1, 1, 4, 4, 7]), (-53760, [1, 1, 1, 1, 1, 4, 5, 6]), (-215040, [1, 1, 1, 1, 1, 15]), (-44800, [1, 1, 1, 1, 2, 3, 4, 7]), (-44800, [1, 1, 1, 1, 3, 3, 4, 6]), (-44800, [1, 1, 1, 1, 3, 4, 4, 5]), (-179200, [1, 1, 1, 1, 3, 13]), (-134400, [1, 1, 1, 1, 4, 12]), (-179200/3, [1, 1, 1, 3, 4, 10])]

def node20Piece6Output_sector0 : RawPoly ℕ := [node20Piece6Output_sector0_chunk0, node20Piece6Output_sector0_chunk1].flatten

def node20Piece6Output : SectorVector := [(0, node20Piece6Output_sector0)]

def node20Piece6UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 1, 1, 1, 3, 4])]

def node20Piece6UnitInput_sector0 : RawPoly ℕ := [node20Piece6UnitInput_sector0_chunk0].flatten

def node20Piece6UnitInput : SectorVector := [(0, node20Piece6UnitInput_sector0)]

def node20Piece6UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 4, 4]), (12, [1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 3, 4]), (48, [1, 1, 1, 1, 1, 1, 1, 1, 3, 9]), (36, [1, 1, 1, 1, 1, 1, 1, 1, 4, 8]), (4, [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 4]), (96, [1, 1, 1, 1, 1, 1, 1, 2, 3, 8]), (72, [1, 1, 1, 1, 1, 1, 1, 2, 4, 7]), (96, [1, 1, 1, 1, 1, 1, 1, 3, 3, 7]), (220, [1, 1, 1, 1, 1, 1, 1, 3, 4, 6]), (48, [1, 1, 1, 1, 1, 1, 1, 3, 5, 5]), (72, [1, 1, 1, 1, 1, 1, 1, 4, 4, 5]), (288, [1, 1, 1, 1, 1, 1, 1, 13]), (48, [1, 1, 1, 1, 1, 1, 2, 2, 3, 7]), (36, [1, 1, 1, 1, 1, 1, 2, 2, 4, 6]), (96, [1, 1, 1, 1, 1, 1, 2, 3, 3, 6]), (312, [1, 1, 1, 1, 1, 1, 2, 3, 4, 5]), (36, [1, 1, 1, 1, 1, 1, 2, 4, 4, 4]), (288, [1, 1, 1, 1, 1, 1, 2, 12]), (48, [1, 1, 1, 1, 1, 1, 3, 3, 3, 5]), (238, [1, 1, 1, 1, 1, 1, 3, 3, 4, 4]), (-216, [1, 1, 1, 1, 1, 1, 3, 11]), (120, [1, 1, 1, 1, 1, 1, 4, 10]), (288, [1, 1, 1, 1, 1, 1, 5, 9]), (288, [1, 1, 1, 1, 1, 1, 6, 8])]

def node20Piece6UnitOutput_sector0_chunk1 : RawPoly ℕ := [(144, [1, 1, 1, 1, 1, 1, 7, 7]), (72, [1, 1, 1, 1, 1, 2, 2, 3, 4, 4]), (72, [1, 1, 1, 1, 1, 2, 3, 3, 3, 4]), (576, [1, 1, 1, 1, 1, 2, 3, 10]), (432, [1, 1, 1, 1, 1, 2, 4, 9]), (576, [1, 1, 1, 1, 1, 3, 3, 9]), (828, [1, 1, 1, 1, 1, 3, 4, 8]), (576, [1, 1, 1, 1, 1, 3, 5, 7]), (288, [1, 1, 1, 1, 1, 3, 6, 6]), (432, [1, 1, 1, 1, 1, 4, 4, 7]), (432, [1, 1, 1, 1, 1, 4, 5, 6]), (1728, [1, 1, 1, 1, 1, 15]), (360, [1, 1, 1, 1, 2, 3, 4, 7]), (360, [1, 1, 1, 1, 3, 3, 4, 6]), (360, [1, 1, 1, 1, 3, 4, 4, 5]), (1440, [1, 1, 1, 1, 3, 13]), (1080, [1, 1, 1, 1, 4, 12]), (480, [1, 1, 1, 3, 4, 10])]

def node20Piece6UnitOutput_sector0 : RawPoly ℕ := [node20Piece6UnitOutput_sector0_chunk0, node20Piece6UnitOutput_sector0_chunk1].flatten

def node20Piece6UnitOutput : SectorVector := [(0, node20Piece6UnitOutput_sector0)]

theorem node20Piece6_check : VectorCertificate (neutralBoundS JR (-4) node20Piece6UnitInput) node20Piece6UnitOutput := by decide +kernel

theorem node20Piece6_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece6Input) = evaluate node20Piece6Output :=
  mode_of_scaled _ _ (-1120/9) node20Piece6UnitInput node20Piece6UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece6_check)

def node20Piece7Input_sector0 : RawPoly ℕ := [(-12, [1, 1, 1, 1, 1, 2, 2, 4])]

def node20Piece7Input : SectorVector := [(0, node20Piece7Input_sector0)]
def node20Piece7Output_sector0_chunk0 : RawPoly ℕ := [(-48, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 4, 4]), (-144, [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 4]), (-576, [1, 1, 1, 1, 1, 1, 1, 2, 2, 9]), (-576, [1, 1, 1, 1, 1, 1, 1, 2, 4, 7]), (-48, [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 4]), (-1152, [1, 1, 1, 1, 1, 1, 2, 2, 2, 8]), (-1152, [1, 1, 1, 1, 1, 1, 2, 2, 3, 7]), (-2784, [1, 1, 1, 1, 1, 1, 2, 2, 4, 6]), (-576, [1, 1, 1, 1, 1, 1, 2, 2, 5, 5]), (-1152, [1, 1, 1, 1, 1, 1, 2, 3, 4, 5]), (-576, [1, 1, 1, 1, 1, 1, 2, 4, 4, 4]), (-4608, [1, 1, 1, 1, 1, 1, 2, 12]), (-1152, [1, 1, 1, 1, 1, 1, 4, 10]), (-576, [1, 1, 1, 1, 1, 2, 2, 2, 2, 7]), (-1152, [1, 1, 1, 1, 1, 2, 2, 2, 3, 6]), (-3168, [1, 1, 1, 1, 1, 2, 2, 2, 4, 5]), (-576, [1, 1, 1, 1, 1, 2, 2, 3, 3, 5]), (-3288, [1, 1, 1, 1, 1, 2, 2, 3, 4, 4]), (2592, [1, 1, 1, 1, 1, 2, 2, 11]), (-192, [1, 1, 1, 1, 1, 2, 3, 3, 3, 4]), (-4608, [1, 1, 1, 1, 1, 2, 3, 10]), (-4800, [1, 1, 1, 1, 1, 2, 4, 9]), (-4608, [1, 1, 1, 1, 1, 2, 5, 8]), (-4608, [1, 1, 1, 1, 1, 2, 6, 7])]

def node20Piece7Output_sector0_chunk1 : RawPoly ℕ := [(-1152, [1, 1, 1, 1, 1, 3, 4, 8]), (-1152, [1, 1, 1, 1, 1, 4, 4, 7]), (-1152, [1, 1, 1, 1, 1, 4, 5, 6]), (-4608, [1, 1, 1, 1, 1, 15]), (-720, [1, 1, 1, 1, 2, 2, 2, 2, 4, 4]), (-720, [1, 1, 1, 1, 2, 2, 2, 3, 3, 4]), (-5760, [1, 1, 1, 1, 2, 2, 2, 10]), (-5760, [1, 1, 1, 1, 2, 2, 3, 9]), (-9000, [1, 1, 1, 1, 2, 2, 4, 8]), (-5760, [1, 1, 1, 1, 2, 2, 5, 7]), (-2880, [1, 1, 1, 1, 2, 2, 6, 6]), (-5760, [1, 1, 1, 1, 2, 3, 4, 7]), (-5760, [1, 1, 1, 1, 2, 4, 4, 6]), (-2880, [1, 1, 1, 1, 2, 4, 5, 5]), (-23040, [1, 1, 1, 1, 2, 14]), (-5760, [1, 1, 1, 1, 4, 12]), (-2880, [1, 1, 1, 2, 2, 2, 4, 7]), (-2880, [1, 1, 1, 2, 2, 3, 4, 6]), (-2880, [1, 1, 1, 2, 2, 4, 4, 5]), (-11520, [1, 1, 1, 2, 2, 13]), (-11520, [1, 1, 1, 2, 4, 11]), (-2880, [1, 1, 2, 2, 4, 10])]

def node20Piece7Output_sector0 : RawPoly ℕ := [node20Piece7Output_sector0_chunk0, node20Piece7Output_sector0_chunk1].flatten

def node20Piece7Output : SectorVector := [(0, node20Piece7Output_sector0)]

def node20Piece7UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 1, 1, 2, 2, 4])]

def node20Piece7UnitInput_sector0 : RawPoly ℕ := [node20Piece7UnitInput_sector0_chunk0].flatten

def node20Piece7UnitInput : SectorVector := [(0, node20Piece7UnitInput_sector0)]

def node20Piece7UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 4, 4]), (12, [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 4]), (48, [1, 1, 1, 1, 1, 1, 1, 2, 2, 9]), (48, [1, 1, 1, 1, 1, 1, 1, 2, 4, 7]), (4, [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 4]), (96, [1, 1, 1, 1, 1, 1, 2, 2, 2, 8]), (96, [1, 1, 1, 1, 1, 1, 2, 2, 3, 7]), (232, [1, 1, 1, 1, 1, 1, 2, 2, 4, 6]), (48, [1, 1, 1, 1, 1, 1, 2, 2, 5, 5]), (96, [1, 1, 1, 1, 1, 1, 2, 3, 4, 5]), (48, [1, 1, 1, 1, 1, 1, 2, 4, 4, 4]), (384, [1, 1, 1, 1, 1, 1, 2, 12]), (96, [1, 1, 1, 1, 1, 1, 4, 10]), (48, [1, 1, 1, 1, 1, 2, 2, 2, 2, 7]), (96, [1, 1, 1, 1, 1, 2, 2, 2, 3, 6]), (264, [1, 1, 1, 1, 1, 2, 2, 2, 4, 5]), (48, [1, 1, 1, 1, 1, 2, 2, 3, 3, 5]), (274, [1, 1, 1, 1, 1, 2, 2, 3, 4, 4]), (-216, [1, 1, 1, 1, 1, 2, 2, 11]), (16, [1, 1, 1, 1, 1, 2, 3, 3, 3, 4]), (384, [1, 1, 1, 1, 1, 2, 3, 10]), (400, [1, 1, 1, 1, 1, 2, 4, 9]), (384, [1, 1, 1, 1, 1, 2, 5, 8]), (384, [1, 1, 1, 1, 1, 2, 6, 7])]

def node20Piece7UnitOutput_sector0_chunk1 : RawPoly ℕ := [(96, [1, 1, 1, 1, 1, 3, 4, 8]), (96, [1, 1, 1, 1, 1, 4, 4, 7]), (96, [1, 1, 1, 1, 1, 4, 5, 6]), (384, [1, 1, 1, 1, 1, 15]), (60, [1, 1, 1, 1, 2, 2, 2, 2, 4, 4]), (60, [1, 1, 1, 1, 2, 2, 2, 3, 3, 4]), (480, [1, 1, 1, 1, 2, 2, 2, 10]), (480, [1, 1, 1, 1, 2, 2, 3, 9]), (750, [1, 1, 1, 1, 2, 2, 4, 8]), (480, [1, 1, 1, 1, 2, 2, 5, 7]), (240, [1, 1, 1, 1, 2, 2, 6, 6]), (480, [1, 1, 1, 1, 2, 3, 4, 7]), (480, [1, 1, 1, 1, 2, 4, 4, 6]), (240, [1, 1, 1, 1, 2, 4, 5, 5]), (1920, [1, 1, 1, 1, 2, 14]), (480, [1, 1, 1, 1, 4, 12]), (240, [1, 1, 1, 2, 2, 2, 4, 7]), (240, [1, 1, 1, 2, 2, 3, 4, 6]), (240, [1, 1, 1, 2, 2, 4, 4, 5]), (960, [1, 1, 1, 2, 2, 13]), (960, [1, 1, 1, 2, 4, 11]), (240, [1, 1, 2, 2, 4, 10])]

def node20Piece7UnitOutput_sector0 : RawPoly ℕ := [node20Piece7UnitOutput_sector0_chunk0, node20Piece7UnitOutput_sector0_chunk1].flatten

def node20Piece7UnitOutput : SectorVector := [(0, node20Piece7UnitOutput_sector0)]

theorem node20Piece7_check : VectorCertificate (neutralBoundS JR (-4) node20Piece7UnitInput) node20Piece7UnitOutput := by decide +kernel

theorem node20Piece7_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece7Input) = evaluate node20Piece7Output :=
  mode_of_scaled _ _ (-12) node20Piece7UnitInput node20Piece7UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece7_check)

def node20Piece8Input_sector0 : RawPoly ℕ := [(-1120/9, [1, 1, 1, 1, 1, 2, 3, 3])]

def node20Piece8Input : SectorVector := [(0, node20Piece8Input_sector0)]
def node20Piece8Output_sector0_chunk0 : RawPoly ℕ := [(-4480/9, [1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 3, 4]), (-4480/3, [1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 3]), (-8960, [1, 1, 1, 1, 1, 1, 1, 2, 3, 8]), (-8960/3, [1, 1, 1, 1, 1, 1, 1, 3, 3, 7]), (-4480/9, [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3]), (-17920, [1, 1, 1, 1, 1, 1, 2, 2, 3, 7]), (-259840/9, [1, 1, 1, 1, 1, 1, 2, 3, 3, 6]), (-17920, [1, 1, 1, 1, 1, 1, 2, 3, 4, 5]), (-26880, [1, 1, 1, 1, 1, 1, 2, 12]), (-17920/3, [1, 1, 1, 1, 1, 1, 3, 3, 3, 5]), (-8960/3, [1, 1, 1, 1, 1, 1, 3, 3, 4, 4]), (-35840, [1, 1, 1, 1, 1, 1, 3, 11]), (-8960, [1, 1, 1, 1, 1, 2, 2, 2, 3, 6]), (-35840, [1, 1, 1, 1, 1, 2, 2, 3, 3, 5]), (-8960, [1, 1, 1, 1, 1, 2, 2, 3, 4, 4]), (-26880, [1, 1, 1, 1, 1, 2, 2, 11]), (-280000/9, [1, 1, 1, 1, 1, 2, 3, 3, 3, 4]), (-8960/3, [1, 1, 1, 1, 1, 2, 3, 10]), (-26880, [1, 1, 1, 1, 1, 2, 4, 9]), (-26880, [1, 1, 1, 1, 1, 2, 5, 8]), (-26880, [1, 1, 1, 1, 1, 2, 6, 7]), (-8960/9, [1, 1, 1, 1, 1, 3, 3, 3, 3, 3]), (-277760/9, [1, 1, 1, 1, 1, 3, 3, 9]), (-35840, [1, 1, 1, 1, 1, 3, 4, 8])]

def node20Piece8Output_sector0_chunk1 : RawPoly ℕ := [(-35840, [1, 1, 1, 1, 1, 3, 5, 7]), (-17920, [1, 1, 1, 1, 1, 3, 6, 6]), (-53760, [1, 1, 1, 1, 1, 15]), (-22400/3, [1, 1, 1, 1, 2, 2, 2, 3, 3, 4]), (-22400/3, [1, 1, 1, 1, 2, 2, 3, 3, 3, 3]), (-89600, [1, 1, 1, 1, 2, 2, 3, 9]), (-280000/3, [1, 1, 1, 1, 2, 3, 3, 8]), (-89600, [1, 1, 1, 1, 2, 3, 4, 7]), (-89600, [1, 1, 1, 1, 2, 3, 5, 6]), (-134400, [1, 1, 1, 1, 2, 14]), (-89600/3, [1, 1, 1, 1, 3, 3, 3, 7]), (-89600/3, [1, 1, 1, 1, 3, 3, 4, 6]), (-44800/3, [1, 1, 1, 1, 3, 3, 5, 5]), (-179200, [1, 1, 1, 1, 3, 13]), (-89600/3, [1, 1, 1, 2, 2, 3, 3, 7]), (-89600/3, [1, 1, 1, 2, 3, 3, 3, 6]), (-89600/3, [1, 1, 1, 2, 3, 3, 4, 5]), (-179200, [1, 1, 1, 2, 3, 12]), (-179200/3, [1, 1, 1, 3, 3, 11]), (-89600/3, [1, 1, 2, 3, 3, 10])]

def node20Piece8Output_sector0 : RawPoly ℕ := [node20Piece8Output_sector0_chunk0, node20Piece8Output_sector0_chunk1].flatten

def node20Piece8Output : SectorVector := [(0, node20Piece8Output_sector0)]

def node20Piece8UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 1, 1, 2, 3, 3])]

def node20Piece8UnitInput_sector0 : RawPoly ℕ := [node20Piece8UnitInput_sector0_chunk0].flatten

def node20Piece8UnitInput : SectorVector := [(0, node20Piece8UnitInput_sector0)]

def node20Piece8UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 3, 4]), (12, [1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 3]), (72, [1, 1, 1, 1, 1, 1, 1, 2, 3, 8]), (24, [1, 1, 1, 1, 1, 1, 1, 3, 3, 7]), (4, [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3]), (144, [1, 1, 1, 1, 1, 1, 2, 2, 3, 7]), (232, [1, 1, 1, 1, 1, 1, 2, 3, 3, 6]), (144, [1, 1, 1, 1, 1, 1, 2, 3, 4, 5]), (216, [1, 1, 1, 1, 1, 1, 2, 12]), (48, [1, 1, 1, 1, 1, 1, 3, 3, 3, 5]), (24, [1, 1, 1, 1, 1, 1, 3, 3, 4, 4]), (288, [1, 1, 1, 1, 1, 1, 3, 11]), (72, [1, 1, 1, 1, 1, 2, 2, 2, 3, 6]), (288, [1, 1, 1, 1, 1, 2, 2, 3, 3, 5]), (72, [1, 1, 1, 1, 1, 2, 2, 3, 4, 4]), (216, [1, 1, 1, 1, 1, 2, 2, 11]), (250, [1, 1, 1, 1, 1, 2, 3, 3, 3, 4]), (24, [1, 1, 1, 1, 1, 2, 3, 10]), (216, [1, 1, 1, 1, 1, 2, 4, 9]), (216, [1, 1, 1, 1, 1, 2, 5, 8]), (216, [1, 1, 1, 1, 1, 2, 6, 7]), (8, [1, 1, 1, 1, 1, 3, 3, 3, 3, 3]), (248, [1, 1, 1, 1, 1, 3, 3, 9]), (288, [1, 1, 1, 1, 1, 3, 4, 8])]

def node20Piece8UnitOutput_sector0_chunk1 : RawPoly ℕ := [(288, [1, 1, 1, 1, 1, 3, 5, 7]), (144, [1, 1, 1, 1, 1, 3, 6, 6]), (432, [1, 1, 1, 1, 1, 15]), (60, [1, 1, 1, 1, 2, 2, 2, 3, 3, 4]), (60, [1, 1, 1, 1, 2, 2, 3, 3, 3, 3]), (720, [1, 1, 1, 1, 2, 2, 3, 9]), (750, [1, 1, 1, 1, 2, 3, 3, 8]), (720, [1, 1, 1, 1, 2, 3, 4, 7]), (720, [1, 1, 1, 1, 2, 3, 5, 6]), (1080, [1, 1, 1, 1, 2, 14]), (240, [1, 1, 1, 1, 3, 3, 3, 7]), (240, [1, 1, 1, 1, 3, 3, 4, 6]), (120, [1, 1, 1, 1, 3, 3, 5, 5]), (1440, [1, 1, 1, 1, 3, 13]), (240, [1, 1, 1, 2, 2, 3, 3, 7]), (240, [1, 1, 1, 2, 3, 3, 3, 6]), (240, [1, 1, 1, 2, 3, 3, 4, 5]), (1440, [1, 1, 1, 2, 3, 12]), (480, [1, 1, 1, 3, 3, 11]), (240, [1, 1, 2, 3, 3, 10])]

def node20Piece8UnitOutput_sector0 : RawPoly ℕ := [node20Piece8UnitOutput_sector0_chunk0, node20Piece8UnitOutput_sector0_chunk1].flatten

def node20Piece8UnitOutput : SectorVector := [(0, node20Piece8UnitOutput_sector0)]

theorem node20Piece8_check : VectorCertificate (neutralBoundS JR (-4) node20Piece8UnitInput) node20Piece8UnitOutput := by decide +kernel

theorem node20Piece8_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece8Input) = evaluate node20Piece8Output :=
  mode_of_scaled _ _ (-1120/9) node20Piece8UnitInput node20Piece8UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece8_check)

def node20Piece9Input_sector0 : RawPoly ℕ := [(-78, [1, 1, 1, 1, 1, 8])]

def node20Piece9Input : SectorVector := [(0, node20Piece9Input_sector0)]
def node20Piece9Output_sector0_chunk0 : RawPoly ℕ := [(-312, [1, 1, 1, 1, 1, 1, 1, 1, 4, 8]), (-936, [1, 1, 1, 1, 1, 1, 1, 2, 3, 8]), (-7488, [1, 1, 1, 1, 1, 1, 1, 13]), (-312, [1, 1, 1, 1, 1, 1, 2, 2, 2, 8]), (-14976, [1, 1, 1, 1, 1, 1, 2, 12]), (-14976, [1, 1, 1, 1, 1, 1, 3, 11]), (-14976, [1, 1, 1, 1, 1, 1, 4, 10]), (-14976, [1, 1, 1, 1, 1, 1, 5, 9]), (-18096, [1, 1, 1, 1, 1, 1, 6, 8]), (-7488, [1, 1, 1, 1, 1, 1, 7, 7]), (-7488, [1, 1, 1, 1, 1, 2, 2, 11]), (-14976, [1, 1, 1, 1, 1, 2, 3, 10]), (-14976, [1, 1, 1, 1, 1, 2, 4, 9]), (-24336, [1, 1, 1, 1, 1, 2, 5, 8]), (-14976, [1, 1, 1, 1, 1, 2, 6, 7]), (-7488, [1, 1, 1, 1, 1, 3, 3, 9]), (-25116, [1, 1, 1, 1, 1, 3, 4, 8]), (-14976, [1, 1, 1, 1, 1, 3, 5, 7]), (-7488, [1, 1, 1, 1, 1, 3, 6, 6]), (-7488, [1, 1, 1, 1, 1, 4, 4, 7]), (-14976, [1, 1, 1, 1, 1, 4, 5, 6]), (-2496, [1, 1, 1, 1, 1, 5, 5, 5]), (330720, [1, 1, 1, 1, 1, 15]), (-4680, [1, 1, 1, 1, 2, 2, 4, 8])]

def node20Piece9Output_sector0_chunk1 : RawPoly ℕ := [(-4680, [1, 1, 1, 1, 2, 3, 3, 8]), (-74880, [1, 1, 1, 1, 2, 14]), (-74880, [1, 1, 1, 1, 3, 13]), (-74880, [1, 1, 1, 1, 4, 12]), (-74880, [1, 1, 1, 1, 5, 11]), (-74880, [1, 1, 1, 1, 6, 10]), (-74880, [1, 1, 1, 1, 7, 9]), (-21060, [1, 1, 1, 1, 8, 8]), (-18720, [1, 1, 1, 2, 7, 8]), (-18720, [1, 1, 1, 3, 6, 8]), (-18720, [1, 1, 1, 4, 5, 8]), (-149760, [1, 1, 1, 17]), (-18720, [1, 1, 8, 10])]

def node20Piece9Output_sector0 : RawPoly ℕ := [node20Piece9Output_sector0_chunk0, node20Piece9Output_sector0_chunk1].flatten

def node20Piece9Output : SectorVector := [(0, node20Piece9Output_sector0)]

def node20Piece9UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 1, 1, 8])]

def node20Piece9UnitInput_sector0 : RawPoly ℕ := [node20Piece9UnitInput_sector0_chunk0].flatten

def node20Piece9UnitInput : SectorVector := [(0, node20Piece9UnitInput_sector0)]

def node20Piece9UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 1, 1, 4, 8]), (12, [1, 1, 1, 1, 1, 1, 1, 2, 3, 8]), (96, [1, 1, 1, 1, 1, 1, 1, 13]), (4, [1, 1, 1, 1, 1, 1, 2, 2, 2, 8]), (192, [1, 1, 1, 1, 1, 1, 2, 12]), (192, [1, 1, 1, 1, 1, 1, 3, 11]), (192, [1, 1, 1, 1, 1, 1, 4, 10]), (192, [1, 1, 1, 1, 1, 1, 5, 9]), (232, [1, 1, 1, 1, 1, 1, 6, 8]), (96, [1, 1, 1, 1, 1, 1, 7, 7]), (96, [1, 1, 1, 1, 1, 2, 2, 11]), (192, [1, 1, 1, 1, 1, 2, 3, 10]), (192, [1, 1, 1, 1, 1, 2, 4, 9]), (312, [1, 1, 1, 1, 1, 2, 5, 8]), (192, [1, 1, 1, 1, 1, 2, 6, 7]), (96, [1, 1, 1, 1, 1, 3, 3, 9]), (322, [1, 1, 1, 1, 1, 3, 4, 8]), (192, [1, 1, 1, 1, 1, 3, 5, 7]), (96, [1, 1, 1, 1, 1, 3, 6, 6]), (96, [1, 1, 1, 1, 1, 4, 4, 7]), (192, [1, 1, 1, 1, 1, 4, 5, 6]), (32, [1, 1, 1, 1, 1, 5, 5, 5]), (-4240, [1, 1, 1, 1, 1, 15]), (60, [1, 1, 1, 1, 2, 2, 4, 8])]

def node20Piece9UnitOutput_sector0_chunk1 : RawPoly ℕ := [(60, [1, 1, 1, 1, 2, 3, 3, 8]), (960, [1, 1, 1, 1, 2, 14]), (960, [1, 1, 1, 1, 3, 13]), (960, [1, 1, 1, 1, 4, 12]), (960, [1, 1, 1, 1, 5, 11]), (960, [1, 1, 1, 1, 6, 10]), (960, [1, 1, 1, 1, 7, 9]), (270, [1, 1, 1, 1, 8, 8]), (240, [1, 1, 1, 2, 7, 8]), (240, [1, 1, 1, 3, 6, 8]), (240, [1, 1, 1, 4, 5, 8]), (1920, [1, 1, 1, 17]), (240, [1, 1, 8, 10])]

def node20Piece9UnitOutput_sector0 : RawPoly ℕ := [node20Piece9UnitOutput_sector0_chunk0, node20Piece9UnitOutput_sector0_chunk1].flatten

def node20Piece9UnitOutput : SectorVector := [(0, node20Piece9UnitOutput_sector0)]

theorem node20Piece9_check : VectorCertificate (neutralBoundS JR (-4) node20Piece9UnitInput) node20Piece9UnitOutput := by decide +kernel

theorem node20Piece9_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece9Input) = evaluate node20Piece9Output :=
  mode_of_scaled _ _ (-78) node20Piece9UnitInput node20Piece9UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece9_check)

def node20Piece10Input_sector0 : RawPoly ℕ := [(640/3, [1, 1, 1, 1, 2, 2, 2, 3])]

def node20Piece10Input : SectorVector := [(0, node20Piece10Input_sector0)]
def node20Piece10Output_sector0_chunk0 : RawPoly ℕ := [(2560/3, [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 4]), (2560, [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3]), (7680, [1, 1, 1, 1, 1, 1, 2, 2, 2, 8]), (15360, [1, 1, 1, 1, 1, 1, 2, 2, 3, 7]), (2560/3, [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3]), (15360, [1, 1, 1, 1, 1, 2, 2, 2, 2, 7]), (156160/3, [1, 1, 1, 1, 1, 2, 2, 2, 3, 6]), (15360, [1, 1, 1, 1, 1, 2, 2, 2, 4, 5]), (30720, [1, 1, 1, 1, 1, 2, 2, 3, 3, 5]), (15360, [1, 1, 1, 1, 1, 2, 2, 3, 4, 4]), (92160, [1, 1, 1, 1, 1, 2, 2, 11]), (61440, [1, 1, 1, 1, 1, 2, 3, 10]), (7680, [1, 1, 1, 1, 2, 2, 2, 2, 2, 6]), (51200, [1, 1, 1, 1, 2, 2, 2, 2, 3, 5]), (7680, [1, 1, 1, 1, 2, 2, 2, 2, 4, 4]), (183040/3, [1, 1, 1, 1, 2, 2, 2, 3, 3, 4]), (25600, [1, 1, 1, 1, 2, 2, 2, 10]), (5120, [1, 1, 1, 1, 2, 2, 3, 3, 3, 3]), (97280, [1, 1, 1, 1, 2, 2, 3, 9]), (92160, [1, 1, 1, 1, 2, 2, 4, 8]), (92160, [1, 1, 1, 1, 2, 2, 5, 7]), (46080, [1, 1, 1, 1, 2, 2, 6, 6]), (61440, [1, 1, 1, 1, 2, 3, 3, 8]), (61440, [1, 1, 1, 1, 2, 3, 4, 7])]

def node20Piece10Output_sector0_chunk1 : RawPoly ℕ := [(61440, [1, 1, 1, 1, 2, 3, 5, 6]), (184320, [1, 1, 1, 1, 2, 14]), (40960, [1, 1, 1, 1, 3, 13]), (10240, [1, 1, 1, 2, 2, 2, 2, 2, 3, 4]), (10240, [1, 1, 1, 2, 2, 2, 2, 3, 3, 3]), (61440, [1, 1, 1, 2, 2, 2, 2, 9]), (138240, [1, 1, 1, 2, 2, 2, 3, 8]), (61440, [1, 1, 1, 2, 2, 2, 4, 7]), (61440, [1, 1, 1, 2, 2, 2, 5, 6]), (122880, [1, 1, 1, 2, 2, 3, 3, 7]), (122880, [1, 1, 1, 2, 2, 3, 4, 6]), (61440, [1, 1, 1, 2, 2, 3, 5, 5]), (368640, [1, 1, 1, 2, 2, 13]), (245760, [1, 1, 1, 2, 3, 12]), (30720, [1, 1, 2, 2, 2, 2, 3, 7]), (30720, [1, 1, 2, 2, 2, 3, 3, 6]), (30720, [1, 1, 2, 2, 2, 3, 4, 5]), (92160, [1, 1, 2, 2, 2, 12]), (184320, [1, 1, 2, 2, 3, 11]), (20480, [1, 2, 2, 2, 3, 10])]

def node20Piece10Output_sector0 : RawPoly ℕ := [node20Piece10Output_sector0_chunk0, node20Piece10Output_sector0_chunk1].flatten

def node20Piece10Output : SectorVector := [(0, node20Piece10Output_sector0)]

def node20Piece10UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 1, 2, 2, 2, 3])]

def node20Piece10UnitInput_sector0 : RawPoly ℕ := [node20Piece10UnitInput_sector0_chunk0].flatten

def node20Piece10UnitInput : SectorVector := [(0, node20Piece10UnitInput_sector0)]

def node20Piece10UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 4]), (12, [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3]), (36, [1, 1, 1, 1, 1, 1, 2, 2, 2, 8]), (72, [1, 1, 1, 1, 1, 1, 2, 2, 3, 7]), (4, [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3]), (72, [1, 1, 1, 1, 1, 2, 2, 2, 2, 7]), (244, [1, 1, 1, 1, 1, 2, 2, 2, 3, 6]), (72, [1, 1, 1, 1, 1, 2, 2, 2, 4, 5]), (144, [1, 1, 1, 1, 1, 2, 2, 3, 3, 5]), (72, [1, 1, 1, 1, 1, 2, 2, 3, 4, 4]), (432, [1, 1, 1, 1, 1, 2, 2, 11]), (288, [1, 1, 1, 1, 1, 2, 3, 10]), (36, [1, 1, 1, 1, 2, 2, 2, 2, 2, 6]), (240, [1, 1, 1, 1, 2, 2, 2, 2, 3, 5]), (36, [1, 1, 1, 1, 2, 2, 2, 2, 4, 4]), (286, [1, 1, 1, 1, 2, 2, 2, 3, 3, 4]), (120, [1, 1, 1, 1, 2, 2, 2, 10]), (24, [1, 1, 1, 1, 2, 2, 3, 3, 3, 3]), (456, [1, 1, 1, 1, 2, 2, 3, 9]), (432, [1, 1, 1, 1, 2, 2, 4, 8]), (432, [1, 1, 1, 1, 2, 2, 5, 7]), (216, [1, 1, 1, 1, 2, 2, 6, 6]), (288, [1, 1, 1, 1, 2, 3, 3, 8]), (288, [1, 1, 1, 1, 2, 3, 4, 7])]

def node20Piece10UnitOutput_sector0_chunk1 : RawPoly ℕ := [(288, [1, 1, 1, 1, 2, 3, 5, 6]), (864, [1, 1, 1, 1, 2, 14]), (192, [1, 1, 1, 1, 3, 13]), (48, [1, 1, 1, 2, 2, 2, 2, 2, 3, 4]), (48, [1, 1, 1, 2, 2, 2, 2, 3, 3, 3]), (288, [1, 1, 1, 2, 2, 2, 2, 9]), (648, [1, 1, 1, 2, 2, 2, 3, 8]), (288, [1, 1, 1, 2, 2, 2, 4, 7]), (288, [1, 1, 1, 2, 2, 2, 5, 6]), (576, [1, 1, 1, 2, 2, 3, 3, 7]), (576, [1, 1, 1, 2, 2, 3, 4, 6]), (288, [1, 1, 1, 2, 2, 3, 5, 5]), (1728, [1, 1, 1, 2, 2, 13]), (1152, [1, 1, 1, 2, 3, 12]), (144, [1, 1, 2, 2, 2, 2, 3, 7]), (144, [1, 1, 2, 2, 2, 3, 3, 6]), (144, [1, 1, 2, 2, 2, 3, 4, 5]), (432, [1, 1, 2, 2, 2, 12]), (864, [1, 1, 2, 2, 3, 11]), (96, [1, 2, 2, 2, 3, 10])]

def node20Piece10UnitOutput_sector0 : RawPoly ℕ := [node20Piece10UnitOutput_sector0_chunk0, node20Piece10UnitOutput_sector0_chunk1].flatten

def node20Piece10UnitOutput : SectorVector := [(0, node20Piece10UnitOutput_sector0)]

theorem node20Piece10_check : VectorCertificate (neutralBoundS JR (-4) node20Piece10UnitInput) node20Piece10UnitOutput := by decide +kernel

theorem node20Piece10_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece10Input) = evaluate node20Piece10Output :=
  mode_of_scaled _ _ (640/3) node20Piece10UnitInput node20Piece10UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece10_check)

def node20Piece11Input_sector0 : RawPoly ℕ := [(-640/3, [1, 1, 1, 1, 3, 6])]

def node20Piece11Input : SectorVector := [(0, node20Piece11Input_sector0)]
def node20Piece11Output_sector0_chunk0 : RawPoly ℕ := [(-2560/3, [1, 1, 1, 1, 1, 1, 1, 3, 4, 6]), (-2560, [1, 1, 1, 1, 1, 1, 2, 3, 3, 6]), (-15360, [1, 1, 1, 1, 1, 1, 3, 11]), (-7680, [1, 1, 1, 1, 1, 1, 6, 8]), (-2560/3, [1, 1, 1, 1, 1, 2, 2, 2, 3, 6]), (-30720, [1, 1, 1, 1, 1, 2, 3, 10]), (-15360, [1, 1, 1, 1, 1, 2, 6, 7]), (-30720, [1, 1, 1, 1, 1, 3, 3, 9]), (-30720, [1, 1, 1, 1, 1, 3, 4, 8]), (-30720, [1, 1, 1, 1, 1, 3, 5, 7]), (-110080/3, [1, 1, 1, 1, 1, 3, 6, 6]), (-15360, [1, 1, 1, 1, 1, 4, 5, 6]), (-92160, [1, 1, 1, 1, 1, 15]), (-15360, [1, 1, 1, 1, 2, 2, 3, 9]), (-7680, [1, 1, 1, 1, 2, 2, 6, 6]), (-30720, [1, 1, 1, 1, 2, 3, 3, 8]), (-30720, [1, 1, 1, 1, 2, 3, 4, 7]), (-66560, [1, 1, 1, 1, 2, 3, 5, 6]), (-7680, [1, 1, 1, 1, 2, 4, 4, 6]), (-92160, [1, 1, 1, 1, 2, 14]), (-15360, [1, 1, 1, 1, 3, 3, 3, 7]), (-183040/3, [1, 1, 1, 1, 3, 3, 4, 6]), (-15360, [1, 1, 1, 1, 3, 3, 5, 5]), (-15360, [1, 1, 1, 1, 3, 4, 4, 5])]

def node20Piece11Output_sector0_chunk1 : RawPoly ℕ := [(348160, [1, 1, 1, 1, 3, 13]), (-92160, [1, 1, 1, 1, 4, 12]), (-92160, [1, 1, 1, 1, 5, 11]), (-25600, [1, 1, 1, 1, 6, 10]), (-92160, [1, 1, 1, 1, 7, 9]), (-46080, [1, 1, 1, 1, 8, 8]), (-10240, [1, 1, 1, 2, 2, 3, 4, 6]), (-10240, [1, 1, 1, 2, 3, 3, 3, 6]), (-122880, [1, 1, 1, 2, 3, 12]), (-61440, [1, 1, 1, 2, 6, 9]), (-122880, [1, 1, 1, 3, 3, 11]), (-122880, [1, 1, 1, 3, 4, 10]), (-122880, [1, 1, 1, 3, 5, 9]), (-138240, [1, 1, 1, 3, 6, 8]), (-61440, [1, 1, 1, 3, 7, 7]), (-61440, [1, 1, 1, 4, 6, 7]), (-61440, [1, 1, 1, 5, 6, 6]), (-368640, [1, 1, 1, 17]), (-30720, [1, 1, 2, 3, 6, 7]), (-30720, [1, 1, 3, 3, 6, 6]), (-30720, [1, 1, 3, 4, 5, 6]), (-184320, [1, 1, 3, 15]), (-92160, [1, 1, 6, 12]), (-20480, [1, 3, 6, 10])]

def node20Piece11Output_sector0 : RawPoly ℕ := [node20Piece11Output_sector0_chunk0, node20Piece11Output_sector0_chunk1].flatten

def node20Piece11Output : SectorVector := [(0, node20Piece11Output_sector0)]

def node20Piece11UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 1, 3, 6])]

def node20Piece11UnitInput_sector0 : RawPoly ℕ := [node20Piece11UnitInput_sector0_chunk0].flatten

def node20Piece11UnitInput : SectorVector := [(0, node20Piece11UnitInput_sector0)]

def node20Piece11UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 1, 3, 4, 6]), (12, [1, 1, 1, 1, 1, 1, 2, 3, 3, 6]), (72, [1, 1, 1, 1, 1, 1, 3, 11]), (36, [1, 1, 1, 1, 1, 1, 6, 8]), (4, [1, 1, 1, 1, 1, 2, 2, 2, 3, 6]), (144, [1, 1, 1, 1, 1, 2, 3, 10]), (72, [1, 1, 1, 1, 1, 2, 6, 7]), (144, [1, 1, 1, 1, 1, 3, 3, 9]), (144, [1, 1, 1, 1, 1, 3, 4, 8]), (144, [1, 1, 1, 1, 1, 3, 5, 7]), (172, [1, 1, 1, 1, 1, 3, 6, 6]), (72, [1, 1, 1, 1, 1, 4, 5, 6]), (432, [1, 1, 1, 1, 1, 15]), (72, [1, 1, 1, 1, 2, 2, 3, 9]), (36, [1, 1, 1, 1, 2, 2, 6, 6]), (144, [1, 1, 1, 1, 2, 3, 3, 8]), (144, [1, 1, 1, 1, 2, 3, 4, 7]), (312, [1, 1, 1, 1, 2, 3, 5, 6]), (36, [1, 1, 1, 1, 2, 4, 4, 6]), (432, [1, 1, 1, 1, 2, 14]), (72, [1, 1, 1, 1, 3, 3, 3, 7]), (286, [1, 1, 1, 1, 3, 3, 4, 6]), (72, [1, 1, 1, 1, 3, 3, 5, 5]), (72, [1, 1, 1, 1, 3, 4, 4, 5])]

def node20Piece11UnitOutput_sector0_chunk1 : RawPoly ℕ := [(-1632, [1, 1, 1, 1, 3, 13]), (432, [1, 1, 1, 1, 4, 12]), (432, [1, 1, 1, 1, 5, 11]), (120, [1, 1, 1, 1, 6, 10]), (432, [1, 1, 1, 1, 7, 9]), (216, [1, 1, 1, 1, 8, 8]), (48, [1, 1, 1, 2, 2, 3, 4, 6]), (48, [1, 1, 1, 2, 3, 3, 3, 6]), (576, [1, 1, 1, 2, 3, 12]), (288, [1, 1, 1, 2, 6, 9]), (576, [1, 1, 1, 3, 3, 11]), (576, [1, 1, 1, 3, 4, 10]), (576, [1, 1, 1, 3, 5, 9]), (648, [1, 1, 1, 3, 6, 8]), (288, [1, 1, 1, 3, 7, 7]), (288, [1, 1, 1, 4, 6, 7]), (288, [1, 1, 1, 5, 6, 6]), (1728, [1, 1, 1, 17]), (144, [1, 1, 2, 3, 6, 7]), (144, [1, 1, 3, 3, 6, 6]), (144, [1, 1, 3, 4, 5, 6]), (864, [1, 1, 3, 15]), (432, [1, 1, 6, 12]), (96, [1, 3, 6, 10])]

def node20Piece11UnitOutput_sector0 : RawPoly ℕ := [node20Piece11UnitOutput_sector0_chunk0, node20Piece11UnitOutput_sector0_chunk1].flatten

def node20Piece11UnitOutput : SectorVector := [(0, node20Piece11UnitOutput_sector0)]

theorem node20Piece11_check : VectorCertificate (neutralBoundS JR (-4) node20Piece11UnitInput) node20Piece11UnitOutput := by decide +kernel

theorem node20Piece11_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece11Input) = evaluate node20Piece11Output :=
  mode_of_scaled _ _ (-640/3) node20Piece11UnitInput node20Piece11UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece11_check)

def node20Piece12Input_sector0 : RawPoly ℕ := [(-224, [1, 1, 1, 1, 4, 5])]

def node20Piece12Input : SectorVector := [(0, node20Piece12Input_sector0)]
def node20Piece12Output_sector0_chunk0 : RawPoly ℕ := [(-896, [1, 1, 1, 1, 1, 1, 1, 4, 4, 5]), (-2688, [1, 1, 1, 1, 1, 1, 2, 3, 4, 5]), (-13440, [1, 1, 1, 1, 1, 1, 4, 10]), (-10752, [1, 1, 1, 1, 1, 1, 5, 9]), (-896, [1, 1, 1, 1, 1, 2, 2, 2, 4, 5]), (-26880, [1, 1, 1, 1, 1, 2, 4, 9]), (-21504, [1, 1, 1, 1, 1, 2, 5, 8]), (-26880, [1, 1, 1, 1, 1, 3, 4, 8]), (-21504, [1, 1, 1, 1, 1, 3, 5, 7]), (-26880, [1, 1, 1, 1, 1, 4, 4, 7]), (-54656, [1, 1, 1, 1, 1, 4, 5, 6]), (-10752, [1, 1, 1, 1, 1, 5, 5, 5]), (-107520, [1, 1, 1, 1, 1, 15]), (-13440, [1, 1, 1, 1, 2, 2, 4, 8]), (-10752, [1, 1, 1, 1, 2, 2, 5, 7]), (-26880, [1, 1, 1, 1, 2, 3, 4, 7]), (-21504, [1, 1, 1, 1, 2, 3, 5, 6]), (-26880, [1, 1, 1, 1, 2, 4, 4, 6]), (-56448, [1, 1, 1, 1, 2, 4, 5, 5]), (-107520, [1, 1, 1, 1, 2, 14]), (-13440, [1, 1, 1, 1, 3, 3, 4, 6]), (-10752, [1, 1, 1, 1, 3, 3, 5, 5]), (-61376, [1, 1, 1, 1, 3, 4, 4, 5]), (-107520, [1, 1, 1, 1, 3, 13])]

def node20Piece12Output_sector0_chunk1 : RawPoly ℕ := [(-4480, [1, 1, 1, 1, 4, 4, 4, 4]), (176960, [1, 1, 1, 1, 4, 12]), (48384, [1, 1, 1, 1, 5, 11]), (-107520, [1, 1, 1, 1, 6, 10]), (-107520, [1, 1, 1, 1, 7, 9]), (-53760, [1, 1, 1, 1, 8, 8]), (-10752, [1, 1, 1, 2, 2, 4, 4, 5]), (-10752, [1, 1, 1, 2, 3, 3, 4, 5]), (-107520, [1, 1, 1, 2, 4, 11]), (-86016, [1, 1, 1, 2, 5, 10]), (-107520, [1, 1, 1, 3, 4, 10]), (-86016, [1, 1, 1, 3, 5, 9]), (-107520, [1, 1, 1, 4, 4, 9]), (-145152, [1, 1, 1, 4, 5, 8]), (-107520, [1, 1, 1, 4, 6, 7]), (-86016, [1, 1, 1, 5, 5, 7]), (-43008, [1, 1, 1, 5, 6, 6]), (-430080, [1, 1, 1, 17]), (-32256, [1, 1, 2, 4, 5, 7]), (-32256, [1, 1, 3, 4, 5, 6]), (-32256, [1, 1, 4, 4, 5, 5]), (-161280, [1, 1, 4, 14]), (-129024, [1, 1, 5, 13]), (-21504, [1, 4, 5, 10])]

def node20Piece12Output_sector0 : RawPoly ℕ := [node20Piece12Output_sector0_chunk0, node20Piece12Output_sector0_chunk1].flatten

def node20Piece12Output : SectorVector := [(0, node20Piece12Output_sector0)]

def node20Piece12UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 1, 4, 5])]

def node20Piece12UnitInput_sector0 : RawPoly ℕ := [node20Piece12UnitInput_sector0_chunk0].flatten

def node20Piece12UnitInput : SectorVector := [(0, node20Piece12UnitInput_sector0)]

def node20Piece12UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 1, 4, 4, 5]), (12, [1, 1, 1, 1, 1, 1, 2, 3, 4, 5]), (60, [1, 1, 1, 1, 1, 1, 4, 10]), (48, [1, 1, 1, 1, 1, 1, 5, 9]), (4, [1, 1, 1, 1, 1, 2, 2, 2, 4, 5]), (120, [1, 1, 1, 1, 1, 2, 4, 9]), (96, [1, 1, 1, 1, 1, 2, 5, 8]), (120, [1, 1, 1, 1, 1, 3, 4, 8]), (96, [1, 1, 1, 1, 1, 3, 5, 7]), (120, [1, 1, 1, 1, 1, 4, 4, 7]), (244, [1, 1, 1, 1, 1, 4, 5, 6]), (48, [1, 1, 1, 1, 1, 5, 5, 5]), (480, [1, 1, 1, 1, 1, 15]), (60, [1, 1, 1, 1, 2, 2, 4, 8]), (48, [1, 1, 1, 1, 2, 2, 5, 7]), (120, [1, 1, 1, 1, 2, 3, 4, 7]), (96, [1, 1, 1, 1, 2, 3, 5, 6]), (120, [1, 1, 1, 1, 2, 4, 4, 6]), (252, [1, 1, 1, 1, 2, 4, 5, 5]), (480, [1, 1, 1, 1, 2, 14]), (60, [1, 1, 1, 1, 3, 3, 4, 6]), (48, [1, 1, 1, 1, 3, 3, 5, 5]), (274, [1, 1, 1, 1, 3, 4, 4, 5]), (480, [1, 1, 1, 1, 3, 13])]

def node20Piece12UnitOutput_sector0_chunk1 : RawPoly ℕ := [(20, [1, 1, 1, 1, 4, 4, 4, 4]), (-790, [1, 1, 1, 1, 4, 12]), (-216, [1, 1, 1, 1, 5, 11]), (480, [1, 1, 1, 1, 6, 10]), (480, [1, 1, 1, 1, 7, 9]), (240, [1, 1, 1, 1, 8, 8]), (48, [1, 1, 1, 2, 2, 4, 4, 5]), (48, [1, 1, 1, 2, 3, 3, 4, 5]), (480, [1, 1, 1, 2, 4, 11]), (384, [1, 1, 1, 2, 5, 10]), (480, [1, 1, 1, 3, 4, 10]), (384, [1, 1, 1, 3, 5, 9]), (480, [1, 1, 1, 4, 4, 9]), (648, [1, 1, 1, 4, 5, 8]), (480, [1, 1, 1, 4, 6, 7]), (384, [1, 1, 1, 5, 5, 7]), (192, [1, 1, 1, 5, 6, 6]), (1920, [1, 1, 1, 17]), (144, [1, 1, 2, 4, 5, 7]), (144, [1, 1, 3, 4, 5, 6]), (144, [1, 1, 4, 4, 5, 5]), (720, [1, 1, 4, 14]), (576, [1, 1, 5, 13]), (96, [1, 4, 5, 10])]

def node20Piece12UnitOutput_sector0 : RawPoly ℕ := [node20Piece12UnitOutput_sector0_chunk0, node20Piece12UnitOutput_sector0_chunk1].flatten

def node20Piece12UnitOutput : SectorVector := [(0, node20Piece12UnitOutput_sector0)]

theorem node20Piece12_check : VectorCertificate (neutralBoundS JR (-4) node20Piece12UnitInput) node20Piece12UnitOutput := by decide +kernel

theorem node20Piece12_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece12Input) = evaluate node20Piece12Output :=
  mode_of_scaled _ _ (-224) node20Piece12UnitInput node20Piece12UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece12_check)

def node20Piece13Input_sector0 : RawPoly ℕ := [(-36, [1, 1, 1, 2, 2, 2, 2, 2])]

def node20Piece13Input : SectorVector := [(0, node20Piece13Input_sector0)]
def node20Piece13Output_sector0_chunk0 : RawPoly ℕ := [(-144, [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 4]), (-432, [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3]), (-4320, [1, 1, 1, 1, 1, 2, 2, 2, 2, 7]), (-144, [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2]), (-9216, [1, 1, 1, 1, 2, 2, 2, 2, 2, 6]), (-8640, [1, 1, 1, 1, 2, 2, 2, 2, 3, 5]), (-4320, [1, 1, 1, 1, 2, 2, 2, 2, 4, 4]), (-34560, [1, 1, 1, 1, 2, 2, 2, 10]), (-6912, [1, 1, 1, 2, 2, 2, 2, 2, 2, 5]), (-11592, [1, 1, 1, 2, 2, 2, 2, 2, 3, 4]), (-1440, [1, 1, 1, 2, 2, 2, 2, 3, 3, 3]), (-10080, [1, 1, 1, 2, 2, 2, 2, 9]), (-34560, [1, 1, 1, 2, 2, 2, 3, 8]), (-34560, [1, 1, 1, 2, 2, 2, 4, 7]), (-34560, [1, 1, 1, 2, 2, 2, 5, 6]), (-69120, [1, 1, 1, 2, 2, 13]), (-1296, [1, 1, 2, 2, 2, 2, 2, 2, 2, 4]), (-1296, [1, 1, 2, 2, 2, 2, 2, 2, 3, 3]), (-18792, [1, 1, 2, 2, 2, 2, 2, 8]), (-25920, [1, 1, 2, 2, 2, 2, 3, 7]), (-25920, [1, 1, 2, 2, 2, 2, 4, 6]), (-12960, [1, 1, 2, 2, 2, 2, 5, 5]), (-103680, [1, 1, 2, 2, 2, 12]), (-2592, [1, 2, 2, 2, 2, 2, 2, 7])]

def node20Piece13Output_sector0_chunk1 : RawPoly ℕ := [(-2592, [1, 2, 2, 2, 2, 2, 3, 6]), (-2592, [1, 2, 2, 2, 2, 2, 4, 5]), (-25920, [1, 2, 2, 2, 2, 11]), (-864, [2, 2, 2, 2, 2, 10])]

def node20Piece13Output_sector0 : RawPoly ℕ := [node20Piece13Output_sector0_chunk0, node20Piece13Output_sector0_chunk1].flatten

def node20Piece13Output : SectorVector := [(0, node20Piece13Output_sector0)]

def node20Piece13UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 2, 2, 2, 2, 2])]

def node20Piece13UnitInput_sector0 : RawPoly ℕ := [node20Piece13UnitInput_sector0_chunk0].flatten

def node20Piece13UnitInput : SectorVector := [(0, node20Piece13UnitInput_sector0)]

def node20Piece13UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 4]), (12, [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3]), (120, [1, 1, 1, 1, 1, 2, 2, 2, 2, 7]), (4, [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2]), (256, [1, 1, 1, 1, 2, 2, 2, 2, 2, 6]), (240, [1, 1, 1, 1, 2, 2, 2, 2, 3, 5]), (120, [1, 1, 1, 1, 2, 2, 2, 2, 4, 4]), (960, [1, 1, 1, 1, 2, 2, 2, 10]), (192, [1, 1, 1, 2, 2, 2, 2, 2, 2, 5]), (322, [1, 1, 1, 2, 2, 2, 2, 2, 3, 4]), (40, [1, 1, 1, 2, 2, 2, 2, 3, 3, 3]), (280, [1, 1, 1, 2, 2, 2, 2, 9]), (960, [1, 1, 1, 2, 2, 2, 3, 8]), (960, [1, 1, 1, 2, 2, 2, 4, 7]), (960, [1, 1, 1, 2, 2, 2, 5, 6]), (1920, [1, 1, 1, 2, 2, 13]), (36, [1, 1, 2, 2, 2, 2, 2, 2, 2, 4]), (36, [1, 1, 2, 2, 2, 2, 2, 2, 3, 3]), (522, [1, 1, 2, 2, 2, 2, 2, 8]), (720, [1, 1, 2, 2, 2, 2, 3, 7]), (720, [1, 1, 2, 2, 2, 2, 4, 6]), (360, [1, 1, 2, 2, 2, 2, 5, 5]), (2880, [1, 1, 2, 2, 2, 12]), (72, [1, 2, 2, 2, 2, 2, 2, 7])]

def node20Piece13UnitOutput_sector0_chunk1 : RawPoly ℕ := [(72, [1, 2, 2, 2, 2, 2, 3, 6]), (72, [1, 2, 2, 2, 2, 2, 4, 5]), (720, [1, 2, 2, 2, 2, 11]), (24, [2, 2, 2, 2, 2, 10])]

def node20Piece13UnitOutput_sector0 : RawPoly ℕ := [node20Piece13UnitOutput_sector0_chunk0, node20Piece13UnitOutput_sector0_chunk1].flatten

def node20Piece13UnitOutput : SectorVector := [(0, node20Piece13UnitOutput_sector0)]

theorem node20Piece13_check : VectorCertificate (neutralBoundS JR (-4) node20Piece13UnitInput) node20Piece13UnitOutput := by decide +kernel

theorem node20Piece13_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece13Input) = evaluate node20Piece13Output :=
  mode_of_scaled _ _ (-36) node20Piece13UnitInput node20Piece13UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece13_check)

def node20Piece14Input_sector0 : RawPoly ℕ := [(160, [1, 1, 1, 2, 2, 6])]

def node20Piece14Input : SectorVector := [(0, node20Piece14Input_sector0)]
def node20Piece14Output_sector0_chunk0 : RawPoly ℕ := [(640, [1, 1, 1, 1, 1, 1, 2, 2, 4, 6]), (1920, [1, 1, 1, 1, 1, 2, 2, 2, 3, 6]), (11520, [1, 1, 1, 1, 1, 2, 2, 11]), (7680, [1, 1, 1, 1, 1, 2, 6, 7]), (640, [1, 1, 1, 1, 2, 2, 2, 2, 2, 6]), (23040, [1, 1, 1, 1, 2, 2, 2, 10]), (23040, [1, 1, 1, 1, 2, 2, 3, 9]), (23040, [1, 1, 1, 1, 2, 2, 4, 8]), (23040, [1, 1, 1, 1, 2, 2, 5, 7]), (29440, [1, 1, 1, 1, 2, 2, 6, 6]), (15360, [1, 1, 1, 1, 2, 3, 5, 6]), (7680, [1, 1, 1, 1, 2, 4, 4, 6]), (92160, [1, 1, 1, 1, 2, 14]), (15360, [1, 1, 1, 1, 6, 10]), (11520, [1, 1, 1, 2, 2, 2, 2, 9]), (23040, [1, 1, 1, 2, 2, 2, 3, 8]), (23040, [1, 1, 1, 2, 2, 2, 4, 7]), (42240, [1, 1, 1, 2, 2, 2, 5, 6]), (11520, [1, 1, 1, 2, 2, 3, 3, 7]), (51520, [1, 1, 1, 2, 2, 3, 4, 6]), (11520, [1, 1, 1, 2, 2, 3, 5, 5]), (11520, [1, 1, 1, 2, 2, 4, 4, 5]), (-261120, [1, 1, 1, 2, 2, 13]), (2560, [1, 1, 1, 2, 3, 3, 3, 6])]

def node20Piece14Output_sector0_chunk1 : RawPoly ℕ := [(92160, [1, 1, 1, 2, 3, 12]), (92160, [1, 1, 1, 2, 4, 11]), (92160, [1, 1, 1, 2, 5, 10]), (64000, [1, 1, 1, 2, 6, 9]), (92160, [1, 1, 1, 2, 7, 8]), (15360, [1, 1, 1, 3, 6, 8]), (15360, [1, 1, 1, 4, 6, 7]), (15360, [1, 1, 1, 5, 6, 6]), (92160, [1, 1, 1, 17]), (5760, [1, 1, 2, 2, 2, 2, 4, 6]), (5760, [1, 1, 2, 2, 2, 3, 3, 6]), (69120, [1, 1, 2, 2, 2, 12]), (69120, [1, 1, 2, 2, 3, 11]), (69120, [1, 1, 2, 2, 4, 10]), (69120, [1, 1, 2, 2, 5, 9]), (83520, [1, 1, 2, 2, 6, 8]), (34560, [1, 1, 2, 2, 7, 7]), (46080, [1, 1, 2, 3, 6, 7]), (46080, [1, 1, 2, 4, 6, 6]), (23040, [1, 1, 2, 5, 5, 6]), (276480, [1, 1, 2, 16]), (46080, [1, 1, 6, 12]), (11520, [1, 2, 2, 2, 6, 7]), (11520, [1, 2, 2, 3, 6, 6])]

def node20Piece14Output_sector0_chunk2 : RawPoly ℕ := [(11520, [1, 2, 2, 4, 5, 6]), (69120, [1, 2, 2, 15]), (46080, [1, 2, 6, 11]), (3840, [2, 2, 6, 10])]

def node20Piece14Output_sector0 : RawPoly ℕ := [node20Piece14Output_sector0_chunk0, node20Piece14Output_sector0_chunk1, node20Piece14Output_sector0_chunk2].flatten

def node20Piece14Output : SectorVector := [(0, node20Piece14Output_sector0)]

def node20Piece14UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 2, 2, 6])]

def node20Piece14UnitInput_sector0 : RawPoly ℕ := [node20Piece14UnitInput_sector0_chunk0].flatten

def node20Piece14UnitInput : SectorVector := [(0, node20Piece14UnitInput_sector0)]

def node20Piece14UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 2, 2, 4, 6]), (12, [1, 1, 1, 1, 1, 2, 2, 2, 3, 6]), (72, [1, 1, 1, 1, 1, 2, 2, 11]), (48, [1, 1, 1, 1, 1, 2, 6, 7]), (4, [1, 1, 1, 1, 2, 2, 2, 2, 2, 6]), (144, [1, 1, 1, 1, 2, 2, 2, 10]), (144, [1, 1, 1, 1, 2, 2, 3, 9]), (144, [1, 1, 1, 1, 2, 2, 4, 8]), (144, [1, 1, 1, 1, 2, 2, 5, 7]), (184, [1, 1, 1, 1, 2, 2, 6, 6]), (96, [1, 1, 1, 1, 2, 3, 5, 6]), (48, [1, 1, 1, 1, 2, 4, 4, 6]), (576, [1, 1, 1, 1, 2, 14]), (96, [1, 1, 1, 1, 6, 10]), (72, [1, 1, 1, 2, 2, 2, 2, 9]), (144, [1, 1, 1, 2, 2, 2, 3, 8]), (144, [1, 1, 1, 2, 2, 2, 4, 7]), (264, [1, 1, 1, 2, 2, 2, 5, 6]), (72, [1, 1, 1, 2, 2, 3, 3, 7]), (322, [1, 1, 1, 2, 2, 3, 4, 6]), (72, [1, 1, 1, 2, 2, 3, 5, 5]), (72, [1, 1, 1, 2, 2, 4, 4, 5]), (-1632, [1, 1, 1, 2, 2, 13]), (16, [1, 1, 1, 2, 3, 3, 3, 6])]

def node20Piece14UnitOutput_sector0_chunk1 : RawPoly ℕ := [(576, [1, 1, 1, 2, 3, 12]), (576, [1, 1, 1, 2, 4, 11]), (576, [1, 1, 1, 2, 5, 10]), (400, [1, 1, 1, 2, 6, 9]), (576, [1, 1, 1, 2, 7, 8]), (96, [1, 1, 1, 3, 6, 8]), (96, [1, 1, 1, 4, 6, 7]), (96, [1, 1, 1, 5, 6, 6]), (576, [1, 1, 1, 17]), (36, [1, 1, 2, 2, 2, 2, 4, 6]), (36, [1, 1, 2, 2, 2, 3, 3, 6]), (432, [1, 1, 2, 2, 2, 12]), (432, [1, 1, 2, 2, 3, 11]), (432, [1, 1, 2, 2, 4, 10]), (432, [1, 1, 2, 2, 5, 9]), (522, [1, 1, 2, 2, 6, 8]), (216, [1, 1, 2, 2, 7, 7]), (288, [1, 1, 2, 3, 6, 7]), (288, [1, 1, 2, 4, 6, 6]), (144, [1, 1, 2, 5, 5, 6]), (1728, [1, 1, 2, 16]), (288, [1, 1, 6, 12]), (72, [1, 2, 2, 2, 6, 7]), (72, [1, 2, 2, 3, 6, 6])]

def node20Piece14UnitOutput_sector0_chunk2 : RawPoly ℕ := [(72, [1, 2, 2, 4, 5, 6]), (432, [1, 2, 2, 15]), (288, [1, 2, 6, 11]), (24, [2, 2, 6, 10])]

def node20Piece14UnitOutput_sector0 : RawPoly ℕ := [node20Piece14UnitOutput_sector0_chunk0, node20Piece14UnitOutput_sector0_chunk1, node20Piece14UnitOutput_sector0_chunk2].flatten

def node20Piece14UnitOutput : SectorVector := [(0, node20Piece14UnitOutput_sector0)]

theorem node20Piece14_check : VectorCertificate (neutralBoundS JR (-4) node20Piece14UnitInput) node20Piece14UnitOutput := by decide +kernel

theorem node20Piece14_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece14Input) = evaluate node20Piece14Output :=
  mode_of_scaled _ _ (160) node20Piece14UnitInput node20Piece14UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece14_check)

def node20Piece15Input_sector0 : RawPoly ℕ := [(1472/3, [1, 1, 1, 2, 3, 5])]

def node20Piece15Input : SectorVector := [(0, node20Piece15Input_sector0)]
def node20Piece15Output_sector0_chunk0 : RawPoly ℕ := [(5888/3, [1, 1, 1, 1, 1, 1, 2, 3, 4, 5]), (5888, [1, 1, 1, 1, 1, 2, 2, 3, 3, 5]), (29440, [1, 1, 1, 1, 1, 2, 3, 10]), (17664, [1, 1, 1, 1, 1, 2, 5, 8]), (11776, [1, 1, 1, 1, 1, 3, 5, 7]), (5888/3, [1, 1, 1, 1, 2, 2, 2, 2, 3, 5]), (58880, [1, 1, 1, 1, 2, 2, 3, 9]), (35328, [1, 1, 1, 1, 2, 2, 5, 7]), (58880, [1, 1, 1, 1, 2, 3, 3, 8]), (58880, [1, 1, 1, 1, 2, 3, 4, 7]), (376832/3, [1, 1, 1, 1, 2, 3, 5, 6]), (35328, [1, 1, 1, 1, 2, 4, 5, 5]), (176640, [1, 1, 1, 1, 2, 14]), (23552, [1, 1, 1, 1, 3, 3, 5, 5]), (11776, [1, 1, 1, 1, 3, 4, 4, 5]), (117760, [1, 1, 1, 1, 3, 13]), (70656, [1, 1, 1, 1, 5, 11]), (29440, [1, 1, 1, 2, 2, 2, 3, 8]), (17664, [1, 1, 1, 2, 2, 2, 5, 6]), (58880, [1, 1, 1, 2, 2, 3, 3, 7]), (58880, [1, 1, 1, 2, 2, 3, 4, 6]), (111872, [1, 1, 1, 2, 2, 3, 5, 5]), (17664, [1, 1, 1, 2, 2, 4, 4, 5]), (176640, [1, 1, 1, 2, 2, 13])]

def node20Piece15Output_sector0_chunk1 : RawPoly ℕ := [(29440, [1, 1, 1, 2, 3, 3, 3, 6]), (420992/3, [1, 1, 1, 2, 3, 3, 4, 5]), (29440/3, [1, 1, 1, 2, 3, 4, 4, 4]), (-1162880/3, [1, 1, 1, 2, 3, 12]), (176640, [1, 1, 1, 2, 4, 11]), (58880, [1, 1, 1, 2, 5, 10]), (176640, [1, 1, 1, 2, 6, 9]), (176640, [1, 1, 1, 2, 7, 8]), (11776/3, [1, 1, 1, 3, 3, 3, 3, 5]), (117760, [1, 1, 1, 3, 3, 11]), (117760, [1, 1, 1, 3, 4, 10]), (365056/3, [1, 1, 1, 3, 5, 9]), (117760, [1, 1, 1, 3, 6, 8]), (58880, [1, 1, 1, 3, 7, 7]), (70656, [1, 1, 1, 4, 5, 8]), (70656, [1, 1, 1, 5, 5, 7]), (35328, [1, 1, 1, 5, 6, 6]), (353280, [1, 1, 1, 17]), (17664, [1, 1, 2, 2, 2, 3, 4, 5]), (17664, [1, 1, 2, 2, 3, 3, 3, 5]), (176640, [1, 1, 2, 2, 3, 11]), (105984, [1, 1, 2, 2, 5, 9]), (176640, [1, 1, 2, 3, 3, 10]), (176640, [1, 1, 2, 3, 4, 9])]

def node20Piece15Output_sector0_chunk2 : RawPoly ℕ := [(256128, [1, 1, 2, 3, 5, 8]), (176640, [1, 1, 2, 3, 6, 7]), (105984, [1, 1, 2, 4, 5, 7]), (105984, [1, 1, 2, 5, 5, 6]), (529920, [1, 1, 2, 16]), (70656, [1, 1, 3, 3, 5, 7]), (70656, [1, 1, 3, 4, 5, 6]), (35328, [1, 1, 3, 5, 5, 5]), (353280, [1, 1, 3, 15]), (211968, [1, 1, 5, 13]), (35328, [1, 2, 2, 3, 5, 7]), (35328, [1, 2, 3, 3, 5, 6]), (35328, [1, 2, 3, 4, 5, 5]), (176640, [1, 2, 3, 14]), (105984, [1, 2, 5, 12]), (70656, [1, 3, 5, 11]), (11776, [2, 3, 5, 10])]

def node20Piece15Output_sector0 : RawPoly ℕ := [node20Piece15Output_sector0_chunk0, node20Piece15Output_sector0_chunk1, node20Piece15Output_sector0_chunk2].flatten

def node20Piece15Output : SectorVector := [(0, node20Piece15Output_sector0)]

def node20Piece15UnitInput_sector0_chunk0 : RawPoly ℕ := [(1, [1, 1, 1, 2, 3, 5])]

def node20Piece15UnitInput_sector0 : RawPoly ℕ := [node20Piece15UnitInput_sector0_chunk0].flatten

def node20Piece15UnitInput : SectorVector := [(0, node20Piece15UnitInput_sector0)]

def node20Piece15UnitOutput_sector0_chunk0 : RawPoly ℕ := [(4, [1, 1, 1, 1, 1, 1, 2, 3, 4, 5]), (12, [1, 1, 1, 1, 1, 2, 2, 3, 3, 5]), (60, [1, 1, 1, 1, 1, 2, 3, 10]), (36, [1, 1, 1, 1, 1, 2, 5, 8]), (24, [1, 1, 1, 1, 1, 3, 5, 7]), (4, [1, 1, 1, 1, 2, 2, 2, 2, 3, 5]), (120, [1, 1, 1, 1, 2, 2, 3, 9]), (72, [1, 1, 1, 1, 2, 2, 5, 7]), (120, [1, 1, 1, 1, 2, 3, 3, 8]), (120, [1, 1, 1, 1, 2, 3, 4, 7]), (256, [1, 1, 1, 1, 2, 3, 5, 6]), (72, [1, 1, 1, 1, 2, 4, 5, 5]), (360, [1, 1, 1, 1, 2, 14]), (48, [1, 1, 1, 1, 3, 3, 5, 5]), (24, [1, 1, 1, 1, 3, 4, 4, 5]), (240, [1, 1, 1, 1, 3, 13]), (144, [1, 1, 1, 1, 5, 11]), (60, [1, 1, 1, 2, 2, 2, 3, 8]), (36, [1, 1, 1, 2, 2, 2, 5, 6]), (120, [1, 1, 1, 2, 2, 3, 3, 7]), (120, [1, 1, 1, 2, 2, 3, 4, 6]), (228, [1, 1, 1, 2, 2, 3, 5, 5]), (36, [1, 1, 1, 2, 2, 4, 4, 5]), (360, [1, 1, 1, 2, 2, 13])]

def node20Piece15UnitOutput_sector0_chunk1 : RawPoly ℕ := [(60, [1, 1, 1, 2, 3, 3, 3, 6]), (286, [1, 1, 1, 2, 3, 3, 4, 5]), (20, [1, 1, 1, 2, 3, 4, 4, 4]), (-790, [1, 1, 1, 2, 3, 12]), (360, [1, 1, 1, 2, 4, 11]), (120, [1, 1, 1, 2, 5, 10]), (360, [1, 1, 1, 2, 6, 9]), (360, [1, 1, 1, 2, 7, 8]), (8, [1, 1, 1, 3, 3, 3, 3, 5]), (240, [1, 1, 1, 3, 3, 11]), (240, [1, 1, 1, 3, 4, 10]), (248, [1, 1, 1, 3, 5, 9]), (240, [1, 1, 1, 3, 6, 8]), (120, [1, 1, 1, 3, 7, 7]), (144, [1, 1, 1, 4, 5, 8]), (144, [1, 1, 1, 5, 5, 7]), (72, [1, 1, 1, 5, 6, 6]), (720, [1, 1, 1, 17]), (36, [1, 1, 2, 2, 2, 3, 4, 5]), (36, [1, 1, 2, 2, 3, 3, 3, 5]), (360, [1, 1, 2, 2, 3, 11]), (216, [1, 1, 2, 2, 5, 9]), (360, [1, 1, 2, 3, 3, 10]), (360, [1, 1, 2, 3, 4, 9])]

def node20Piece15UnitOutput_sector0_chunk2 : RawPoly ℕ := [(522, [1, 1, 2, 3, 5, 8]), (360, [1, 1, 2, 3, 6, 7]), (216, [1, 1, 2, 4, 5, 7]), (216, [1, 1, 2, 5, 5, 6]), (1080, [1, 1, 2, 16]), (144, [1, 1, 3, 3, 5, 7]), (144, [1, 1, 3, 4, 5, 6]), (72, [1, 1, 3, 5, 5, 5]), (720, [1, 1, 3, 15]), (432, [1, 1, 5, 13]), (72, [1, 2, 2, 3, 5, 7]), (72, [1, 2, 3, 3, 5, 6]), (72, [1, 2, 3, 4, 5, 5]), (360, [1, 2, 3, 14]), (216, [1, 2, 5, 12]), (144, [1, 3, 5, 11]), (24, [2, 3, 5, 10])]

def node20Piece15UnitOutput_sector0 : RawPoly ℕ := [node20Piece15UnitOutput_sector0_chunk0, node20Piece15UnitOutput_sector0_chunk1, node20Piece15UnitOutput_sector0_chunk2].flatten

def node20Piece15UnitOutput : SectorVector := [(0, node20Piece15UnitOutput_sector0)]

theorem node20Piece15_check : VectorCertificate (neutralBoundS JR (-4) node20Piece15UnitInput) node20Piece15UnitOutput := by decide +kernel

theorem node20Piece15_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-4)
    (evaluate node20Piece15Input) = evaluate node20Piece15Output :=
  mode_of_scaled _ _ (1472/3) node20Piece15UnitInput node20Piece15UnitOutput _ _
    (by decide +kernel) (by decide +kernel)
    (neutralBound_value JR _ _ _ node20Piece15_check)

end VOA.Classification.COne.OrbC2h
