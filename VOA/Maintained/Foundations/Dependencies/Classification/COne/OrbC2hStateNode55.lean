import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hBounded
import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hAssemble
import VOA.Maintained.Foundations.Dependencies.Classification.COne.OrbC2hStateNode53
set_option maxSynthPendingDepth 3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option linter.style.longLine false
namespace VOA.Classification.COne.OrbC2h
open VOA VOA.LatGen VOA.LatGen.Triplet VOA.SparseRational PlusC2Eval PlusUnitary
  PlusC2 OrbC2c OrbC2e OrbC2f OrbC2g LatMod
def node55_sector0 : RawPoly ℕ := []

def node55_sector1 : RawPoly ℕ := []

def node55_sector2 : RawPoly ℕ := []

def node55 : SectorVector := [(-2, node55_sector0), (0, node55_sector1), (2, node55_sector2)]
theorem node55_check : VectorCertificate (neutralBoundS JR (-15) node53) node55 := by decide +kernel

theorem node55_value : (V2m 4 four_ge_one).smul (ls 4 JR) (-15) (evaluate node53) = evaluate node55 :=
  neutralBound_value JR (-15) node53 node55 node55_check

end VOA.Classification.COne.OrbC2h
