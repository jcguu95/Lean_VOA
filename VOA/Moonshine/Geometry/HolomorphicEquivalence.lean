/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Copyright (c) 2026 The moonshine geometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Holomorphic bijections between complex curves

The inverse is holomorphic without a compactness hypothesis. This lets the
already-proved injectivity and surjectivity conditions in the Conway–Norton
statement identify the constructed cusp compactification with the standard
Riemann sphere.
-/

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace VOA.Moonshine.Geometry

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]

omit [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 X]
  [IsManifold 𝓘(ℂ) 1 Y] in
/-- An injective map on a complex curve is not constant on any neighbourhood. -/
theorem not_eventuallyConst_of_injective {f : X → Y} (hf : Injective f) (x : X) :
    ¬ EventuallyConst f (𝓝 x) := by
  intro h
  have : Nonempty Y := ⟨f x⟩
  obtain ⟨c, hc⟩ := eventuallyConst_iff_exists_eventuallyEq.mp h
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have heq : ∀ᶠ z : ℂ in 𝓝 (e x), z = e x := by
    filter_upwards [(e.tendsto_symm hx).eventually hc,
      e.open_target.mem_nhds (e.map_source hx)] with z hz hz'
    have hzx : e.symm z = x := hf (hz.trans hc.self_of_nhds.symm)
    calc
      z = e (e.symm z) := (e.right_inv hz').symm
      _ = e x := congrArg e hzx
  have heq' : ∀ᶠ z : ℂ in 𝓝[≠] (e x), z = e x :=
    heq.filter_mono nhdsWithin_le_nhds
  obtain ⟨z, hz, hzx⟩ := (heq'.and self_mem_nhdsWithin).exists
  exact hzx hz

/-- A holomorphic bijection between complex curves is a biholomorphism. -/
noncomputable def biholomorphOfBijective {f : X → Y}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hbij : Bijective f) :
    X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y := by
  have hhomeo : IsHomeomorph f :=
    ⟨hf.continuous,
      TauCeti.RiemannSurface.isOpenMap_of_forall_not_eventuallyConst hf
        (not_eventuallyConst_of_injective hbij.injective), hbij⟩
  exact
    { toEquiv := (hhomeo.homeomorph f).toEquiv
      contMDiff_toFun := hf.contMDiff
      contMDiff_invFun := (hhomeo.mdifferentiable_symm hf).contMDiff }

@[simp]
theorem biholomorphOfBijective_apply {f : X → Y}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hbij : Bijective f) (x : X) :
    biholomorphOfBijective hf hbij x = f x := rfl

end VOA.Moonshine.Geometry
