import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hNode0Parts
set_option maxSynthPendingDepth 3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option linter.style.longLine false
namespace VOA.Classification.COne.OrbC2h
open VOA VOA.LatGen VOA.LatGen.Triplet VOA.SparseRational PlusC2Eval PlusUnitary
  PlusC2 OrbC2c OrbC2e OrbC2f OrbC2g LatMod
def node0_sector0 : RawPoly ℕ := []

def node0_sector1_chunk0 : RawPoly ℕ := [(256/15015, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2]), (4736/3465, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4]), (1024/315, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3]), (64/63, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2]), (64/9, [1, 1, 1, 1, 1, 1, 1, 1, 1, 6]), (768/35, [1, 1, 1, 1, 1, 1, 1, 1, 2, 5]), (128/21, [1, 1, 1, 1, 1, 1, 1, 1, 3, 4]), (16, [1, 1, 1, 1, 1, 1, 1, 2, 2, 4]), (-640/21, [1, 1, 1, 1, 1, 1, 1, 2, 3, 3]), (8, [1, 1, 1, 1, 1, 1, 1, 8]), (64/3, [1, 1, 1, 1, 1, 1, 2, 2, 2, 3]), (64/7, [1, 1, 1, 1, 1, 1, 2, 7]), (-64, [1, 1, 1, 1, 1, 1, 3, 6]), (-96/5, [1, 1, 1, 1, 1, 1, 4, 5]), (28/5, [1, 1, 1, 1, 1, 2, 2, 2, 2, 2]), (56, [1, 1, 1, 1, 1, 2, 2, 6]), (-64/5, [1, 1, 1, 1, 1, 2, 3, 5]), (-102, [1, 1, 1, 1, 1, 2, 4, 4]), (-592/3, [1, 1, 1, 1, 1, 3, 3, 4]), (-312/5, [1, 1, 1, 1, 1, 10]), (128, [1, 1, 1, 1, 2, 2, 2, 5]), (-160, [1, 1, 1, 1, 3, 8]), (-1440/7, [1, 1, 1, 1, 4, 7]), (-64, [1, 1, 1, 1, 5, 6])]

def node0_sector1_chunk1 : RawPoly ℕ := [(-80, [1, 1, 1, 2, 2, 2, 2, 4]), (800/3, [1, 1, 1, 2, 2, 2, 3, 3]), (120, [1, 1, 1, 2, 2, 8]), (1600/7, [1, 1, 1, 2, 3, 7]), (-200, [1, 1, 1, 2, 4, 6]), (672/5, [1, 1, 1, 2, 5, 5]), (-192, [1, 1, 1, 3, 4, 5]), (-120, [1, 1, 1, 4, 4, 4]), (-80, [1, 1, 1, 12]), (-56, [1, 1, 2, 2, 2, 2, 2, 3]), (-480/7, [1, 1, 2, 2, 2, 7]), (400, [1, 1, 2, 2, 3, 6]), (-144, [1, 1, 2, 2, 4, 5]), (640, [1, 1, 2, 3, 3, 5]), (-180, [1, 1, 2, 3, 4, 4]), (960/11, [1, 1, 2, 11]), (800/9, [1, 1, 3, 3, 3, 4]), (144, [1, 1, 3, 10]), (-160, [1, 1, 4, 9]), (48, [1, 1, 5, 8]), (-114/7, [1, 2, 2, 2, 2, 2, 2, 2]), (-180, [1, 2, 2, 2, 2, 6]), (-32, [1, 2, 2, 2, 3, 5]), (-285, [1, 2, 2, 2, 4, 4])]

def node0_sector1_chunk2 : RawPoly ℕ := [(200, [1, 2, 2, 3, 3, 4]), (-132, [1, 2, 2, 10]), (1280/9, [1, 2, 3, 3, 3, 3]), (320, [1, 2, 3, 9]), (-210, [1, 2, 4, 8]), (384/7, [1, 2, 5, 7]), (240, [1, 3, 3, 8]), (480/7, [1, 3, 4, 7]), (256, [1, 3, 5, 6]), (-120, [1, 4, 4, 6]), (-48/5, [1, 4, 5, 5]), (240/7, [1, 14]), (-312/5, [2, 2, 2, 2, 2, 5]), (-160, [2, 2, 2, 2, 3, 4]), (160/9, [2, 2, 2, 3, 3, 3]), (-160, [2, 2, 2, 9]), (-60, [2, 2, 3, 8]), (-240, [2, 2, 4, 7]), (-144, [2, 2, 5, 6]), (960/7, [2, 3, 3, 7]), (-40, [2, 3, 4, 6]), (288/5, [2, 3, 5, 5]), (-132, [2, 4, 4, 5]), (-960/13, [2, 13])]

def node0_sector1_chunk3 : RawPoly ℕ := [(640/9, [3, 3, 3, 6]), (96, [3, 3, 4, 5]), (-20, [3, 4, 4, 4]), (80, [3, 12]), (-480/11, [4, 11]), (48/5, [5, 10])]

def node0_sector1 : RawPoly ℕ := [node0_sector1_chunk0, node0_sector1_chunk1, node0_sector1_chunk2, node0_sector1_chunk3].flatten

def node0_sector2 : RawPoly ℕ := []

def node0 : SectorVector := [(-2, node0_sector0), (0, node0_sector1), (2, node0_sector2)]
theorem node0_check : VectorCertificate (node0Pieces.flatMap Prod.snd) node0 := by decide +kernel

theorem node0_value : (V2m 4 four_ge_one).smul (EP 4 four_ge_one) (-3) (evaluate nineData) = evaluate node0 :=
  mode_of_pieces _ _ _ _ node0Pieces node0Pieces_input node0_check node0Pieces_each

end VOA.Classification.COne.OrbC2h
