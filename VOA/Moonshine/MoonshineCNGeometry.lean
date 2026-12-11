/-
Copyright (c) 2026 The moonshine geometry contributors. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
-/
import VOA.Moonshine.Geometry.GeometricHauptmodul
import VOA.Moonshine.MoonshineCNFinalAudit

/-!
# The geometric Conway–Norton conclusion

The existing unconditional Conway–Norton theorem supplies the eight analytic
conditions. The generic geometric bridge turns those conditions into a
biholomorphism from TauCeti's independently constructed cusp compactification
to the standard Riemann sphere. The biholomorphism is the McKay–Thompson
function on the interior and retains its prescribed q-normalization.

This downstream file imports the final Conway–Norton audit. The generic
geometric bridge has no dependency on that audit or on CFSG.
-/

noncomputable section

open Filter Matrix MulAction Topology UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups

namespace VOA.Moonshine.ConwayNorton

open Geometry
open VOA.Moonshine.Geometry
open Subgroup.CompactifiedQuotient

/-- Every McKay–Thompson function is the specified normalized biholomorphic
coordinate on the cusp compactification of its moonshine group. -/
theorem conwayNorton_geometric (g : AutMonster.AutVnat) :
    ∃ (Γ : Subgroup (GL (Fin 2) ℝ)) (N : ℕ) (hΓ : IsMoonshineGroup Γ N),
      letI : Γ.HasDetOne := hΓ.2.1
      letI : DiscreteTopology (pslSubgroup Γ) := pslSubgroup_discrete hΓ
      ∃ E : (pslSubgroup Γ).CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ,
        (∀ z : ℍ,
          E (ofQuotient (Quotient.mk (orbitRel (pslSubgroup Γ) ℍ) z)) =
            (mckayThompsonFun g z : OnePoint ℂ)) ∧
        E (ofCusp (VOA.Moonshine.Geometry.IsNormalizedHauptmodul.infinityCuspOrbit
          (isCusp_infty hΓ))) = (OnePoint.infty : OnePoint ℂ) ∧
        Tendsto (fun z : ℍ =>
          OnePoint.affineChart (E (ofQuotient (Quotient.mk (orbitRel (pslSubgroup Γ) ℍ) z))) -
            (qPar z)⁻¹) atImInfty (𝓝 0) := by
  obtain ⟨Γ, N, hΓ, hf⟩ := conwayNorton g
  refine ⟨Γ, N, hΓ, ?_⟩
  letI : Γ.HasDetOne := hΓ.2.1
  letI : DiscreteTopology (pslSubgroup Γ) := pslSubgroup_discrete hΓ
  refine ⟨VOA.Moonshine.Geometry.IsNormalizedHauptmodul.geometricEquiv hf
    (isCusp_infty hΓ), ?_, ?_, ?_⟩
  · exact VOA.Moonshine.Geometry.IsNormalizedHauptmodul.geometricEquiv_interior hf
      (isCusp_infty hΓ)
  · exact VOA.Moonshine.Geometry.IsNormalizedHauptmodul.geometricEquiv_infty hf
      (isCusp_infty hΓ)
  · exact VOA.Moonshine.Geometry.IsNormalizedHauptmodul.geometricEquiv_normalized hf
      (isCusp_infty hΓ)

end VOA.Moonshine.ConwayNorton

#print axioms VOA.Moonshine.ConwayNorton.conwayNorton_geometric
