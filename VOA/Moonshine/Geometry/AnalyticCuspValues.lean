/-
Copyright (c) 2026 The moonshine geometry contributors. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
-/
import VOA.Moonshine.HauptmodulDefinitions
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Cusp values of the analytic normalized Hauptmodul

This file uses the exact `ConwayNorton.IsNormalizedHauptmodul` of Lean_VOA v1.1.
The normalization implies convergence to infinity in the one-point compactification of `ℂ`.
Finite cusp values are unique, and an invariant function has the same cusp value on each
group orbit. The resulting sphere-valued cusp function is therefore constant on cusp orbits.

These are analytic and topological ingredients for a geometric extension. No Riemann-surface
structure or holomorphic extension across a cusp is asserted here.
-/

noncomputable section

namespace VOA.Moonshine.Geometry

open UpperHalfPlane Filter Topology Matrix
open ConwayNorton
open scoped MatrixGroups OnePoint

/-- The usual parameter approaches zero through nonzero values at the infinite cusp. -/
theorem qPar_tendsto_nhdsNE_zero :
    Tendsto qPar atImInfty (𝓝[≠] (0 : ℂ)) := by
  exact (Function.Periodic.qParam_tendsto (by norm_num : (0 : ℝ) < 1)).comp
    tendsto_coe_atImInfty

/-- The principal term in the normalization escapes every bounded set. -/
theorem norm_inv_qPar_tendsto_atTop :
    Tendsto (fun τ : ℍ => ‖(qPar τ)⁻¹‖) atImInfty atTop := by
  exact tendsto_norm_cobounded_atTop.comp
    (tendsto_inv₀_nhdsNE_zero.comp qPar_tendsto_nhdsNE_zero)

/-- A vanishing error cannot cancel the divergent principal part `q⁻¹`. -/
theorem normalized_norm_tendsto_atTop {f : ℍ → ℂ}
    (hf : Tendsto (fun τ : ℍ => f τ - (qPar τ)⁻¹) atImInfty (𝓝 0)) :
    Tendsto (fun τ : ℍ => ‖f τ‖) atImInfty atTop := by
  have herr : Tendsto (fun τ : ℍ => ‖f τ - (qPar τ)⁻¹‖) atImInfty (𝓝 (0 : ℝ)) := by
    simpa using hf.norm
  have hb : ∀ᶠ τ : ℍ in atImInfty, ‖f τ - (qPar τ)⁻¹‖ ≤ 1 :=
    (herr.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono
      fun _ h => le_of_lt h
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [norm_inv_qPar_tendsto_atTop.eventually_ge_atTop (b + 1), hb]
    with τ hq he
  have hn := norm_sub_norm_le ((qPar τ)⁻¹) (f τ)
  rw [norm_sub_rev] at hn
  linarith

/-- The normalized analytic function has the sphere value `∞` at the infinite cusp. -/
theorem normalized_tendsto_sphere_infty {f : ℍ → ℂ}
    (hf : Tendsto (fun τ : ℍ => f τ - (qPar τ)⁻¹) atImInfty (𝓝 0)) :
    Tendsto (fun τ : ℍ => (f τ : OnePoint ℂ)) atImInfty (𝓝 (∞ : OnePoint ℂ)) := by
  have hc : Tendsto f atImInfty (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.mp (normalized_norm_tendsto_atTop hf)
  exact OnePoint.tendsto_coe_infty.comp hc

/-- Positive scaling matrices exist for every real projective cusp. -/
theorem exists_sendsInftyTo (c : OnePoint ℝ) :
    ∃ γ : GL (Fin 2) ℝ, SendsInftyTo γ c := by
  obtain ⟨γ, hγ⟩ := OnePoint.exists_mem_SL2 ℝ c
  refine ⟨SpecialLinearGroup.mapGL ℝ γ, ?_, hγ⟩
  simp [SpecialLinearGroup.det_mapGL]

/-- The horoball filter is nontrivial, so two finite values at a cusp agree. -/
theorem hasCuspValue_unique {f : ℍ → ℂ} {c : OnePoint ℝ} {w w' : ℂ}
    (hw : HasCuspValue f c w) (hw' : HasCuspValue f c w') : w = w' := by
  obtain ⟨γ, hγ⟩ := exists_sendsInftyTo c
  exact tendsto_nhds_unique (hw γ hγ) (hw' γ hγ)

/-- The finite cusp limit also gives its limit in the Riemann sphere topology. -/
theorem hasCuspValue_tendsto_sphere {f : ℍ → ℂ} {c : OnePoint ℝ} {w : ℂ}
    (hw : HasCuspValue f c w) {γ : GL (Fin 2) ℝ} (hγ : SendsInftyTo γ c) :
    Tendsto (fun τ : ℍ => (f (γ • τ) : OnePoint ℂ)) atImInfty
      (𝓝 (w : OnePoint ℂ)) :=
  OnePoint.continuous_coe.continuousAt.tendsto.comp (hw γ hγ)

/-- A change of positive scaling matrix that fixes infinity preserves the cusp filter. -/
theorem tendsto_scaling_atImInfty {γ : GL (Fin 2) ℝ}
    (hγ : γ • cuspInfty = cuspInfty) :
    Tendsto (fun τ : ℍ => γ • τ) atImInfty atImInfty := by
  exact tendsto_smul_atImInfty (OnePoint.smul_infty_eq_self_iff.mp hγ)

/-- A finite cusp value transports along a group element of positive determinant. -/
theorem hasCuspValue_smul {Γ : Subgroup (GL (Fin 2) ℝ)} {f : ℍ → ℂ}
    (hinv : ∀ γ ∈ Γ, ∀ τ : ℍ, f (γ • τ) = f τ)
    {δ : GL (Fin 2) ℝ} (hδ : δ ∈ Γ) (hdet : 0 < (δ.det : ℝ))
    {c : OnePoint ℝ} {w : ℂ} (hw : HasCuspValue f c w) :
    HasCuspValue f (δ • c) w := by
  intro γ hγ
  have hs : SendsInftyTo (δ⁻¹ * γ) c := by
    constructor
    · simpa using mul_pos (inv_pos.mpr hdet) hγ.1
    · calc
        (δ⁻¹ * γ) • cuspInfty = δ⁻¹ • (γ • cuspInfty) := mul_smul _ _ _
        _ = c := by rw [hγ.2, inv_smul_smul]
  have ht := hw (δ⁻¹ * γ) hs
  have heq : (fun τ : ℍ => f ((δ⁻¹ * γ) • τ)) = fun τ : ℍ => f (γ • τ) := by
    funext τ
    rw [mul_smul, hinv δ⁻¹ (Γ.inv_mem hδ)]
  rwa [heq] at ht

/-- Being a cusp outside the orbit of infinity is preserved by the group action. -/
theorem isOtherCusp_smul {Γ : Subgroup (GL (Fin 2) ℝ)} {c : OnePoint ℝ}
    (hc : IsOtherCusp Γ c) {δ : GL (Fin 2) ℝ} (hδ : δ ∈ Γ) :
    IsOtherCusp Γ (δ • c) := by
  refine ⟨hc.1.smul_of_mem hδ, ?_⟩
  intro γ hγ heq
  apply hc.2 (δ⁻¹ * γ) (Γ.mul_mem (Γ.inv_mem hδ) hγ)
  calc
    (δ⁻¹ * γ) • cuspInfty = δ⁻¹ • (γ • cuspInfty) := mul_smul _ _ _
    _ = c := by rw [heq, inv_smul_smul]

theorem isOtherCusp_smul_iff {Γ : Subgroup (GL (Fin 2) ℝ)} {c : OnePoint ℝ}
    {δ : GL (Fin 2) ℝ} (hδ : δ ∈ Γ) :
    IsOtherCusp Γ (δ • c) ↔ IsOtherCusp Γ c := by
  refine ⟨fun hc => ?_, fun hc => isOtherCusp_smul hc hδ⟩
  simpa using isOtherCusp_smul hc (Γ.inv_mem hδ)

namespace IsNormalizedHauptmodul

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {f : ℍ → ℂ}

/-- The normalized Hauptmodul takes the value infinity at the infinite cusp. -/
theorem tendsto_sphere_infty (hf : ConwayNorton.IsNormalizedHauptmodul Γ f) :
    Tendsto (fun τ : ℍ => (f τ : OnePoint ℂ)) atImInfty (𝓝 (∞ : OnePoint ℂ)) :=
  normalized_tendsto_sphere_infty hf.normalized

/-- The unique finite value at a cusp outside the orbit of infinity. -/
noncomputable def finiteCuspValue (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    (c : OnePoint ℝ) (hc : IsOtherCusp Γ c) : ℂ :=
  (hf.cuspFinite c hc).choose

theorem finiteCuspValue_spec (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    (c : OnePoint ℝ) (hc : IsOtherCusp Γ c) :
    HasCuspValue f c (finiteCuspValue hf c hc) :=
  (hf.cuspFinite c hc).choose_spec

theorem finiteCuspValue_eq (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    {c : OnePoint ℝ} (hc : IsOtherCusp Γ c) {w : ℂ} (hw : HasCuspValue f c w) :
    finiteCuspValue hf c hc = w :=
  hasCuspValue_unique (finiteCuspValue_spec hf c hc) hw

theorem finiteCuspValue_smul (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    {c : OnePoint ℝ} (hc : IsOtherCusp Γ c) {δ : GL (Fin 2) ℝ}
    (hδ : δ ∈ Γ) (hdet : 0 < (δ.det : ℝ)) :
    finiteCuspValue hf (δ • c) (isOtherCusp_smul hc hδ) = finiteCuspValue hf c hc := by
  apply finiteCuspValue_eq hf
  exact hasCuspValue_smul hf.invariant hδ hdet (finiteCuspValue_spec hf c hc)

/-- A sphere-valued cusp function; only its restriction to genuine cusps is used geometrically.
The orbit of infinity has value infinity, and all other cusp orbits have their unique finite value. -/
noncomputable def cuspSphereValue (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    (c : OnePoint ℝ) : OnePoint ℂ := by
  classical
  exact if hc : IsOtherCusp Γ c then
    (finiteCuspValue hf c hc : OnePoint ℂ) else ∞

theorem cuspSphereValue_of_other (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    {c : OnePoint ℝ} (hc : IsOtherCusp Γ c) :
    cuspSphereValue hf c = (finiteCuspValue hf c hc : OnePoint ℂ) := by
  simp [cuspSphereValue, hc]

theorem cuspSphereValue_of_not_other (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    {c : OnePoint ℝ} (hc : ¬ IsOtherCusp Γ c) :
    cuspSphereValue hf c = ∞ := by
  simp [cuspSphereValue, hc]

theorem cuspSphereValue_infty (hf : ConwayNorton.IsNormalizedHauptmodul Γ f) :
    cuspSphereValue hf cuspInfty = ∞ := by
  apply cuspSphereValue_of_not_other hf
  intro hc
  exact hc.2 1 Γ.one_mem (one_smul _ _)

theorem cuspSphereValue_smul (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    {δ : GL (Fin 2) ℝ} (hδ : δ ∈ Γ) (hdet : 0 < (δ.det : ℝ)) (c : OnePoint ℝ) :
    cuspSphereValue hf (δ • c) = cuspSphereValue hf c := by
  by_cases hc : IsOtherCusp Γ c
  · rw [cuspSphereValue_of_other hf (isOtherCusp_smul hc hδ),
      cuspSphereValue_of_other hf hc, finiteCuspValue_smul hf hc hδ hdet]
  · rw [cuspSphereValue_of_not_other hf ((isOtherCusp_smul_iff hδ).not.mpr hc),
      cuspSphereValue_of_not_other hf hc]

/-- At every genuine cusp, the specified sphere value is the horoball limit in every positive
scaling coordinate. For the orbit of infinity, invariance reduces the assertion to the
normalization and an upper-triangular change of scaling. -/
theorem cuspSphereValue_tendsto (hf : ConwayNorton.IsNormalizedHauptmodul Γ f)
    {c : OnePoint ℝ} (hc : IsCusp c Γ) {γ : GL (Fin 2) ℝ}
    (hγ : SendsInftyTo γ c) :
    Tendsto (fun τ : ℍ => (f (γ • τ) : OnePoint ℂ)) atImInfty
      (𝓝 (cuspSphereValue hf c)) := by
  classical
  by_cases ho : IsOtherCusp Γ c
  · rw [cuspSphereValue_of_other hf ho]
    exact hasCuspValue_tendsto_sphere (finiteCuspValue_spec hf c ho) hγ
  · rw [cuspSphereValue_of_not_other hf ho]
    have horbit : ∃ δ ∈ Γ, δ • cuspInfty = c := by
      by_contra h
      exact ho ⟨hc, fun δ hδ hδc => h ⟨δ, hδ, hδc⟩⟩
    obtain ⟨δ, hδ, hδc⟩ := horbit
    have hfix : (δ⁻¹ * γ) • cuspInfty = cuspInfty := by
      rw [mul_smul, hγ.2, ← hδc, inv_smul_smul]
    have ht := (tendsto_sphere_infty hf).comp (tendsto_scaling_atImInfty hfix)
    have heq : (fun τ : ℍ => (f ((δ⁻¹ * γ) • τ) : OnePoint ℂ)) =
        fun τ : ℍ => (f (γ • τ) : OnePoint ℂ) := by
      funext τ
      rw [mul_smul, hf.invariant δ⁻¹ (Γ.inv_mem hδ)]
    simpa only [Function.comp_def, heq] using ht

end IsNormalizedHauptmodul

end VOA.Moonshine.Geometry
