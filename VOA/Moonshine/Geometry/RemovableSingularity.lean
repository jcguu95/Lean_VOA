/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import VOA.Moonshine.Geometry.HolomorphicEquivalence
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Filling continuous punctured holomorphic maps of complex curves

This is Riemann's removable singularity theorem in charts. It applies equally
when the target value is the infinity point of the standard Riemann sphere.
The argument is adapted from TauCeti commit
c1e702bc2a8f258a2e37cbcf7fbeb3306f4083cc, Complex/Chart.lean.
-/

open Filter Function IsManifold Set Topology
open scoped Manifold

namespace VOA.Moonshine.Geometry

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
  {f : X → Y} {x : X}

/-- Differentiability of the chart representative and continuity give holomorphy. -/
theorem mdifferentiableAt_of_differentiableAt_chartAt (hc : ContinuousAt f x)
    (hF : DifferentiableAt ℂ
      (fun z ↦ chartAt ℂ (f x) (f ((chartAt ℂ x).symm z))) (chartAt ℂ x x)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
  rw [mdifferentiableAt_iff]
  refine ⟨hc, ?_⟩
  simpa [writtenInExtChartAt, Function.comp_def, mfld_simps] using hF.differentiableWithinAt

/-- A continuous map holomorphic on a punctured neighbourhood is holomorphic. -/
theorem mdifferentiableAt_of_continuousAt_of_eventually_nhdsNE (hc : ContinuousAt f x)
    (hf : ∀ᶠ y in 𝓝[≠] x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
  set c := chartAt ℂ x
  set c' := chartAt ℂ (f x)
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hc'fx : f x ∈ c'.source := mem_chart_source ℂ (f x)
  have hcont : Tendsto (fun z ↦ f (c.symm z)) (𝓝 (c x)) (𝓝 (f x)) :=
    hc.tendsto.comp (c.tendsto_symm hcx)
  obtain ⟨V, hV, hfV⟩ := (eventually_nhdsWithin_iff.1 hf).exists_mem
  set s := c.target ∩ c.symm ⁻¹' V ∩ (fun z ↦ f (c.symm z)) ⁻¹' c'.source
  have hs : s ∈ 𝓝 (c x) :=
    inter_mem (inter_mem (c.open_target.mem_nhds (c.map_source hcx))
      ((c.tendsto_symm hcx).eventually hV)) (hcont.eventually (c'.open_source.mem_nhds hc'fx))
  refine mdifferentiableAt_of_differentiableAt_chartAt hc
    (?_ : DifferentiableAt ℂ (fun z ↦ c' (f (c.symm z))) (c x))
  refine ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).mp
    ⟨fun z hz ↦ ?_, ?_⟩).differentiableAt hs
  · obtain ⟨⟨⟨hzt, hzV⟩, hzs⟩, hzx⟩ := hz
    have hne : c.symm z ≠ x := fun h ↦ hzx (by rw [← h, c.right_inv hzt, mem_singleton_iff])
    have hd := ((mdifferentiableWithinAt_iff_of_mem_maximalAtlas (chart_mem_maximalAtlas x)
      (chart_mem_maximalAtlas (f x)) (c.map_target hzt) hzs).1
        (mdifferentiableWithinAt_univ.2 (hfV _ hzV hne))).2
    simp only [mfld_simps, Function.comp_def] at hd
    have hu : DifferentiableWithinAt ℂ (fun z ↦ c' (f (c.symm z))) univ z := by
      convert hd using 1
      exact (c.right_inv hzt).symm
    exact hu.mono (subset_univ _)
  · exact (c'.continuousAt hc'fx).comp_of_eq
      (hc.comp_of_eq (c.continuousAt_symm (c.map_source hcx)) (c.left_inv hcx))
      (by rw [c.left_inv hcx])

end VOA.Moonshine.Geometry
