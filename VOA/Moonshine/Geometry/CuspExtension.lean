/-
Copyright (c) 2026 The moonshine geometry contributors. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
-/
import VOA.Moonshine.Geometry.RemovableSingularity
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Manifold
import TauCeti.Analysis.Complex.Fuchsian.Descent

/-!
# Extending a holomorphic quotient coordinate across its cusps

The domain is TauCeti's independently constructed cusp compactification. The
target is the standard Riemann sphere with affine and inversion charts. A
horoball limit supplies continuity at a cusp; Riemann's theorem then supplies
holomorphy there. In particular, a pole is handled in the target inversion chart.
-/

noncomputable section

open Filter Function IsManifold MulAction Set Topology UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups

namespace VOA.Moonshine.Geometry

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]

open Subgroup.CompactifiedQuotient

/-- The ordinary orbit quotient of the specified invariant function. -/
def descendedCoordinate (f : ℍ → ℂ)
    (hinv : ∀ (g : Γ) (z : ℍ), f (g • z) = f z) :
    orbitRel.Quotient Γ ℍ → ℂ :=
  Quotient.lift f (by
    intro z w h
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
    exact hinv g w)

@[simp] theorem descendedCoordinate_quotientMk (f : ℍ → ℂ)
    (hinv : ∀ (g : Γ) (z : ℍ), f (g • z) = f z) (z : ℍ) :
    descendedCoordinate f hinv (Quotient.mk (orbitRel Γ ℍ) z) = f z := rfl

theorem mdifferentiable_descendedCoordinate {f : ℍ → ℂ}
    (hinv : ∀ (g : Γ) (z : ℍ), f (g • z) = f z)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (descendedCoordinate f hinv) :=
  (Γ.mdifferentiable_iff_comp_quotientMk).mpr hf

/-- Fill an ordinary quotient coordinate with its specified cusp values. -/
def filledCoordinate (F : orbitRel.Quotient Γ ℍ → ℂ)
    (v : Γ.CuspOrbit → OnePoint ℂ) : Γ.CompactifiedQuotient → OnePoint ℂ
  | .ofQuotient p => (F p : OnePoint ℂ)
  | .ofCusp C => v C

@[simp] theorem filledCoordinate_ofQuotient
    (F : orbitRel.Quotient Γ ℍ → ℂ) (v : Γ.CuspOrbit → OnePoint ℂ)
    (p : orbitRel.Quotient Γ ℍ) :
    filledCoordinate F v (ofQuotient p) = (F p : OnePoint ℂ) := rfl

@[simp] theorem filledCoordinate_ofCusp
    (F : orbitRel.Quotient Γ ℍ → ℂ) (v : Γ.CuspOrbit → OnePoint ℂ)
    (C : Γ.CuspOrbit) : filledCoordinate F v (ofCusp C) = v C := rfl

/-- A limit in the scaling coordinate is continuity at the corresponding cusp. -/
theorem continuousAt_filledCoordinate_ofCusp
    (F : orbitRel.Quotient Γ ℍ → ℂ) (v : Γ.CuspOrbit → OnePoint ℂ)
    (D : Γ.CuspDatum)
    (hlim : Tendsto (fun z : ℍ =>
      (F (Quotient.mk (orbitRel Γ ℍ) (D.scaling⁻¹ • z)) : OnePoint ℂ))
      atImInfty (𝓝 (v D.cuspOrbit))) :
    ContinuousAt (filledCoordinate F v) (ofCusp D.cuspOrbit) := by
  apply tendsto_def.mpr
  intro S hS
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp (hlim.eventually hS)
  apply (mem_nhds_ofCusp_iff D).mpr
  refine ⟨A, ?_⟩
  intro x hx
  cases x with
  | ofCusp C =>
    have hC := (ofCusp_mem_cuspNhd_iff D A).mp hx
    subst C
    change v D.cuspOrbit ∈ S
    exact mem_of_mem_nhds hS
  | ofQuotient p =>
    obtain ⟨z, hz, rfl⟩ := (ofQuotient_mem_cuspNhd_iff D A).mp hx
    have h := hA (D.scaling • z) ((TauCeti.Subgroup.CuspDatum.mem_horodisc D).mp hz).le
    change (F (Quotient.mk (orbitRel Γ ℍ) z) : OnePoint ℂ) ∈ S
    simpa only [Set.mem_ofPred_eq, Set.mem_eq_mem, Set.mem_preimage, inv_smul_smul] using h

/-- Holomorphy in the interior is unchanged by adjoining cusp points. -/
theorem mdifferentiableAt_filledCoordinate_ofQuotient
    {F : orbitRel.Quotient Γ ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (v : Γ.CuspOrbit → OnePoint ℂ) (p : orbitRel.Quotient Γ ℍ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (filledCoordinate F v) (ofQuotient p) := by
  rw [mdifferentiableAt_iff_source_of_mem_source (mem_chart_source ℂ (ofQuotient p))]
  have h := (OnePoint.mdifferentiableAt_coe_comp_iff.mpr
    (hF ((chartAt ℂ p).symm (chartAt ℂ p p)))).comp _
    (mdifferentiableAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p)
      ((chartAt ℂ p).map_source (mem_chart_source ℂ p)))
  simpa only [mfld_simps, mdifferentiableWithinAt_univ,
    chartAt_ofQuotient, ofQuotientChart_ofQuotient,
    ofQuotientChart_symm_apply, filledCoordinate, Function.comp_def] using h

/-- A filled coordinate is holomorphic if every cusp value is its horoball limit. -/
theorem mdifferentiable_filledCoordinate
    {F : orbitRel.Quotient Γ ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (v : Γ.CuspOrbit → OnePoint ℂ)
    (hlim : ∀ D : Γ.CuspDatum, Tendsto (fun z : ℍ =>
      (F (Quotient.mk (orbitRel Γ ℍ) (D.scaling⁻¹ • z)) : OnePoint ℂ))
      atImInfty (𝓝 (v D.cuspOrbit))) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (filledCoordinate F v) := by
  intro x
  cases x with
  | ofQuotient p => exact mdifferentiableAt_filledCoordinate_ofQuotient hF v p
  | ofCusp C =>
    let D := C.cuspDatum
    have hDC : D.cuspOrbit = C := by simp [D]
    have hc : ContinuousAt (filledCoordinate F v) (ofCusp C) := by
      simpa only [hDC] using continuousAt_filledCoordinate_ofCusp F v D (hlim D)
    apply mdifferentiableAt_of_continuousAt_of_eventually_nhdsNE hc
    have hnhd : cuspNhd D 0 ∈ 𝓝 (ofCusp C) := by
      simpa only [hDC] using cuspNhd_mem_nhds D 0
    filter_upwards [nhdsWithin_le_nhds hnhd, self_mem_nhdsWithin] with y hy hne
    cases y with
    | ofQuotient p => exact mdifferentiableAt_filledCoordinate_ofQuotient hF v p
    | ofCusp C' =>
      have heq : C' = C := ((ofCusp_mem_cuspNhd_iff D 0).mp hy).trans hDC
      exact False.elim (hne (congrArg ofCusp heq))

/-- The specified filled coordinate, rather than an unrelated abstract map,
identifies the cusp compactification with the standard sphere. -/
def geometricCoordinate
    {F : orbitRel.Quotient Γ ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (v : Γ.CuspOrbit → OnePoint ℂ)
    (hlim : ∀ D : Γ.CuspDatum, Tendsto (fun z : ℍ =>
      (F (Quotient.mk (orbitRel Γ ℍ) (D.scaling⁻¹ • z)) : OnePoint ℂ))
      atImInfty (𝓝 (v D.cuspOrbit)))
    (hbij : Bijective (filledCoordinate F v)) :
    Γ.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
  biholomorphOfBijective (mdifferentiable_filledCoordinate hF v hlim) hbij

@[simp] theorem geometricCoordinate_apply
    {F : orbitRel.Quotient Γ ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (v : Γ.CuspOrbit → OnePoint ℂ)
    (hlim : ∀ D : Γ.CuspDatum, Tendsto (fun z : ℍ =>
      (F (Quotient.mk (orbitRel Γ ℍ) (D.scaling⁻¹ • z)) : OnePoint ℂ))
      atImInfty (𝓝 (v D.cuspOrbit)))
    (hbij : Bijective (filledCoordinate F v)) (x : Γ.CompactifiedQuotient) :
    geometricCoordinate hF v hlim hbij x = filledCoordinate F v x := rfl

end VOA.Moonshine.Geometry
