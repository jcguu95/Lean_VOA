/-
Copyright (c) 2026 The moonshine geometry contributors. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
-/
import VOA.Moonshine.Geometry.GroupAdapter
import VOA.Moonshine.Geometry.AnalyticCuspValues
import VOA.Moonshine.Geometry.CoordinateBijective

/-!
# The exact analytic Hauptmodul as a geometric coordinate

The input is the existing eight-field `ConwayNorton.IsNormalizedHauptmodul`.
The output is a biholomorphism from the independently constructed cusp
compactification of the effective projective group to the Riemann sphere.
Its value at an interior orbit is the original function, and its value at
the infinite cusp is infinity. The original `q⁻¹ + o(1)` normalization is
retained by the same coordinate.
-/

noncomputable section

open Filter Function Matrix MulAction Topology UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups

namespace VOA.Moonshine.Geometry

open ConwayNorton ConwayNorton.Geometry
open Subgroup.CompactifiedQuotient

namespace IsNormalizedHauptmodul

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {f : ℍ → ℂ}

/-- The original invariant function is invariant under the effective group. -/
theorem psl_invariant (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    (p : pslSubgroup Γ) (z : ℍ) : f (p • z) = f z := by
  obtain ⟨a, ha, hpa⟩ := mem_pslSubgroup.mp p.property
  change f ((p : PSL(2, ℝ)) • z) = f z
  rw [← hpa, psl_smul_upperHalfPlane]
  exact hf.invariant _ ha z

/-- The specified sphere-valued cusp function descends to the actual cusp orbits. -/
def cuspOrbitValue (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    (C : (pslSubgroup Γ).CuspOrbit) : OnePoint ℂ :=
  Quotient.lift (fun c : (pslSubgroup Γ).cuspPoints => cuspSphereValue hf c) (by
    intro c d h
    obtain ⟨p, hp⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
    obtain ⟨a, ha, hpa⟩ := mem_pslSubgroup.mp p.property
    have hs : (a : GL (Fin 2) ℝ) • (d : OnePoint ℝ) = (c : OnePoint ℝ) := by
      have hx := congrArg (fun b : (pslSubgroup Γ).cuspPoints => (b : OnePoint ℝ)) hp
      change (p : PSL(2, ℝ)) • (d : OnePoint ℝ) = (c : OnePoint ℝ) at hx
      rwa [← hpa, psl_smul_boundary] at hx
    rw [← hs]
    exact cuspSphereValue_smul hf ha (by simp) _)
    ((pslSubgroup Γ).cuspOrbitEquivQuotientCuspPoints C)

@[simp] theorem cuspOrbitValue_cuspOrbitMk
    (hf : ConwayNorton.IsNormalizedHauptmodul Γ f) (c : (pslSubgroup Γ).cuspPoints) :
    cuspOrbitValue hf ((pslSubgroup Γ).cuspOrbitMk c) = cuspSphereValue hf c := rfl

@[simp] theorem cuspOrbitValue_cuspDatum
    (hf : ConwayNorton.IsNormalizedHauptmodul Γ f) (D : (pslSubgroup Γ).CuspDatum) :
    cuspOrbitValue hf D.cuspOrbit = cuspSphereValue hf D.cusp := rfl

/-- The distinguished cusp is the effective orbit of the original infinity cusp. -/
def infinityCuspOrbit (hinfty : IsCusp cuspInfty Γ) : (pslSubgroup Γ).CuspOrbit :=
  (pslSubgroup Γ).cuspOrbitMk
    ⟨cuspInfty, (isCuspPoint_pslSubgroup_iff Γ cuspInfty).mpr hinfty⟩

@[simp] theorem cuspOrbitValue_infinityCuspOrbit
    (hf : ConwayNorton.IsNormalizedHauptmodul Γ f) (hinfty : IsCusp cuspInfty Γ) :
    cuspOrbitValue hf (infinityCuspOrbit hinfty) = (OnePoint.infty : OnePoint ℂ) :=
  cuspSphereValue_infty hf

/-- Distinctness from the distinguished orbit is exactly the original other-cusp predicate. -/
theorem cuspOrbitMk_ne_infinity_iff (hinfty : IsCusp cuspInfty Γ)
    (c : (pslSubgroup Γ).cuspPoints) :
    (pslSubgroup Γ).cuspOrbitMk c ≠ infinityCuspOrbit hinfty ↔
      IsOtherCusp Γ (c : OnePoint ℝ) := by
  rw [isOtherCusp_pslSubgroup_iff]
  constructor
  · intro hne
    refine ⟨c.property, ?_⟩
    rintro ⟨p, hp, hpc⟩
    apply hne
    apply (Subgroup.cuspOrbitMk_eq_iff _ _).mpr
    exact mem_orbit_iff.mpr ⟨⟨p, hp⟩, hpc⟩
  · rintro ⟨_, hn⟩ heq
    obtain ⟨p, hp⟩ := mem_orbit_iff.mp ((Subgroup.cuspOrbitMk_eq_iff _ _).mp heq)
    exact hn ⟨p, p.property, hp⟩

variable [DiscreteTopology (pslSubgroup Γ)]

/-- The injectivity field is injectivity of the actual ordinary quotient coordinate. -/
theorem descendedCoordinate_injective (hf : ConwayNorton.IsNormalizedHauptmodul Γ f) :
    Injective (descendedCoordinate f (psl_invariant hf)) := by
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  intro z w hzw
  obtain ⟨g, hg, hgz⟩ := hf.injective z w hzw
  obtain ⟨a, ha, haz⟩ := (psl_orbit_upperHalfPlane_iff Γ z w).mpr ⟨g, hg, hgz⟩
  exact (Quotient.sound (orbitRel_apply.mpr
    (mem_orbit_iff.mpr ⟨⟨a, ha⟩, haz⟩))).symm

theorem cuspOrbitValue_finite (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    (hinfty : IsCusp cuspInfty Γ) (C : (pslSubgroup Γ).CuspOrbit)
    (hC : C ≠ infinityCuspOrbit hinfty) :
    cuspOrbitValue hf C ≠ (OnePoint.infty : OnePoint ℂ) := by
  obtain ⟨c, rfl⟩ := Subgroup.cuspOrbitMk_surjective C
  have hc := (cuspOrbitMk_ne_infinity_iff hinfty c).mp hC
  rw [cuspOrbitValue_cuspOrbitMk, cuspSphereValue_of_other hf hc]
  exact OnePoint.coe_ne_infty _

theorem cuspOrbitValue_finite_injective (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    (hinfty : IsCusp cuspInfty Γ) (C D : (pslSubgroup Γ).CuspOrbit)
    (hC : C ≠ infinityCuspOrbit hinfty) (hD : D ≠ infinityCuspOrbit hinfty)
    (hCD : cuspOrbitValue hf C = cuspOrbitValue hf D) : C = D := by
  obtain ⟨c, rfl⟩ := Subgroup.cuspOrbitMk_surjective C
  obtain ⟨d, rfl⟩ := Subgroup.cuspOrbitMk_surjective D
  have hc := (cuspOrbitMk_ne_infinity_iff hinfty c).mp hC
  have hd := (cuspOrbitMk_ne_infinity_iff hinfty d).mp hD
  rw [cuspOrbitValue_cuspOrbitMk, cuspOrbitValue_cuspOrbitMk,
    cuspSphereValue_of_other hf hc, cuspSphereValue_of_other hf hd] at hCD
  have hval := OnePoint.coe_injective hCD
  have hdc : HasCuspValue f (d : OnePoint ℝ) (finiteCuspValue hf c hc) := by
    rw [hval]
    exact finiteCuspValue_spec hf d hd
  obtain ⟨g, hg, hgc⟩ := hf.cuspValue_injective c d _ hc hd
    (finiteCuspValue_spec hf c hc) hdc
  obtain ⟨p, hp, hpc⟩ := (psl_orbit_boundary_iff Γ c d).mpr ⟨g, hg, hgc⟩
  apply Eq.symm
  exact (Subgroup.cuspOrbitMk_eq_iff _ _).mpr (mem_orbit_iff.mpr ⟨⟨p, hp⟩, hpc⟩)

theorem descendedCoordinate_not_cuspValue (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    (hinfty : IsCusp cuspInfty Γ) (p : orbitRel.Quotient (pslSubgroup Γ) ℍ)
    (C : (pslSubgroup Γ).CuspOrbit) (hC : C ≠ infinityCuspOrbit hinfty) :
    (descendedCoordinate f (psl_invariant hf) p : OnePoint ℂ) ≠ cuspOrbitValue hf C := by
  obtain ⟨c, rfl⟩ := Subgroup.cuspOrbitMk_surjective C
  have hc := (cuspOrbitMk_ne_infinity_iff hinfty c).mp hC
  refine Quotient.inductionOn p ?_
  intro z hz
  rw [descendedCoordinate_quotientMk, cuspOrbitValue_cuspOrbitMk,
    cuspSphereValue_of_other hf hc] at hz
  exact hf.cuspValue_not_attained c _ hc (finiteCuspValue_spec hf c hc) z
    (OnePoint.coe_injective hz)

theorem descendedCoordinate_and_cusps_cover (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    (w : ℂ) :
    (∃ p, descendedCoordinate f (psl_invariant hf) p = w) ∨
      ∃ C, cuspOrbitValue hf C = (w : OnePoint ℂ) := by
  rcases hf.surjective w with ⟨z, hz⟩ | ⟨c, hc, hw⟩
  · exact Or.inl ⟨Quotient.mk (orbitRel (pslSubgroup Γ) ℍ) z, hz⟩
  · refine Or.inr ⟨(pslSubgroup Γ).cuspOrbitMk
      ⟨c, (isCuspPoint_pslSubgroup_iff Γ c).mpr hc.1⟩, ?_⟩
    rw [cuspOrbitValue_cuspOrbitMk, cuspSphereValue_of_other hf hc,
      finiteCuspValue_eq hf hc hw]

/-- The eight fields establish bijectivity of the very coordinate extended holomorphically. -/
theorem filledCoordinate_bijective (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    (hinfty : IsCusp cuspInfty Γ) :
    Bijective (filledCoordinate (descendedCoordinate f (psl_invariant hf))
      (cuspOrbitValue hf)) :=
  filledCoordinate_bijective_of_distinguished_infty (infinityCuspOrbit hinfty)
    (cuspOrbitValue_infinityCuspOrbit hf hinfty) (descendedCoordinate_injective hf)
    (cuspOrbitValue_finite hf hinfty) (cuspOrbitValue_finite_injective hf hinfty)
    (descendedCoordinate_not_cuspValue hf hinfty) (descendedCoordinate_and_cusps_cover hf)

/-- The exact cusp-value predicate supplies the horoball limits in TauCeti's cusp charts. -/
theorem cuspOrbitValue_tendsto (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    (D : (pslSubgroup Γ).CuspDatum) :
    Tendsto (fun z : ℍ => (descendedCoordinate f (psl_invariant hf)
      (Quotient.mk (orbitRel (pslSubgroup Γ) ℍ) (D.scaling⁻¹ • z)) : OnePoint ℂ))
      atImInfty (𝓝 (cuspOrbitValue hf D.cuspOrbit)) := by
  obtain ⟨a, ha⟩ := (QuotientGroup.mk'_surjective (Subgroup.center SL(2, ℝ)))
    (D.scaling⁻¹ : PSL(2, ℝ))
  change (a : PSL(2, ℝ)) = D.scaling⁻¹ at ha
  have hs : SendsInftyTo (a : GL (Fin 2) ℝ) D.cusp := by
    refine ⟨by simp, ?_⟩
    rw [← psl_smul_boundary, ha]
    change D.scaling⁻¹ • (OnePoint.infty : OnePoint ℝ) = D.cusp
    rw [← D.scaling_smul_cusp, inv_smul_smul]
  have hc : IsCusp D.cusp Γ := (isCuspPoint_pslSubgroup_iff Γ D.cusp).mp D.isCuspPoint
  have ht := cuspSphereValue_tendsto hf hc hs
  have hsmul (z : ℍ) :
      (a : GL (Fin 2) ℝ) • z = (D.scaling⁻¹ : PSL(2, ℝ)) • z := by
    rw [← psl_smul_upperHalfPlane, ha]
  simpa only [descendedCoordinate_quotientMk, cuspOrbitValue_cuspDatum,
    hsmul] using ht

/-- The specified normalized Hauptmodul is a biholomorphic coordinate on the independently
constructed compactified modular curve. -/
def geometricEquiv (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    (hinfty : IsCusp cuspInfty Γ) :
    (pslSubgroup Γ).CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
  geometricCoordinate (mdifferentiable_descendedCoordinate (psl_invariant hf) hf.holomorphic)
    (cuspOrbitValue hf) (cuspOrbitValue_tendsto hf) (filledCoordinate_bijective hf hinfty)

@[simp] theorem geometricEquiv_interior (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    (hinfty : IsCusp cuspInfty Γ) (z : ℍ) :
    geometricEquiv hf hinfty (ofQuotient (Quotient.mk (orbitRel (pslSubgroup Γ) ℍ) z)) =
      (f z : OnePoint ℂ) := rfl

@[simp] theorem geometricEquiv_infty (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    (hinfty : IsCusp cuspInfty Γ) :
    geometricEquiv hf hinfty (ofCusp (infinityCuspOrbit hinfty)) =
      (OnePoint.infty : OnePoint ℂ) :=
  cuspOrbitValue_infinityCuspOrbit hf hinfty

/-- The original q-normalization belongs to the same geometric coordinate. -/
theorem geometricEquiv_normalized (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    (hinfty : IsCusp cuspInfty Γ) :
    Tendsto (fun z : ℍ =>
      OnePoint.affineChart (geometricEquiv hf hinfty
        (ofQuotient (Quotient.mk (orbitRel (pslSubgroup Γ) ℍ) z))) -
          (qPar z)⁻¹) atImInfty (𝓝 0) := by
  simpa only [geometricEquiv_interior, OnePoint.affineChart_coe] using hf.normalized

end IsNormalizedHauptmodul

/-- Under the original moonshine-group hypotheses, the original eight analytic conditions
produce the specified normalized biholomorphic coordinate, without additional assumptions. -/
def geometricHauptmodul {Γ : Subgroup (GL (Fin 2) ℝ)} {N : ℕ} {f : ℍ → ℂ}
    (hΓ : IsMoonshineGroup Γ N) (hf : ConwayNorton.IsNormalizedHauptmodul Γ f) :
    letI : Γ.HasDetOne := hΓ.2.1
    letI : DiscreteTopology (pslSubgroup Γ) := pslSubgroup_discrete hΓ
    (pslSubgroup Γ).CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ := by
  letI : Γ.HasDetOne := hΓ.2.1
  letI : DiscreteTopology (pslSubgroup Γ) := pslSubgroup_discrete hΓ
  exact IsNormalizedHauptmodul.geometricEquiv hf (isCusp_infty hΓ)

end VOA.Moonshine.Geometry

#print axioms VOA.Moonshine.Geometry.geometricHauptmodul
