/-
Copyright (c) 2026 The moonshine geometry contributors. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
-/
import VOA.Moonshine.HauptmodulDefinitions
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Basic
import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# The effective projective group of a moonshine group

The Conway–Norton statement uses determinant-one subgroups of `GL(2, ℝ)`.
TauCeti's Fuchsian geometry uses subgroups of `PSL(2, ℝ)`. This file identifies
their upper-half-plane and boundary orbits, their cusp points, and the
discreteness hypothesis needed by the geometric construction.
-/

noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups

namespace VOA.Moonshine.ConwayNorton.Geometry

/-- The special-linear preimage of a matrix group. -/
def slSubgroup (Γ : Subgroup (GL (Fin 2) ℝ)) : Subgroup SL(2, ℝ) :=
  Γ.comap Matrix.SpecialLinearGroup.toGL

/-- The effective projective group acting on the upper half-plane. -/
def pslSubgroup (Γ : Subgroup (GL (Fin 2) ℝ)) : Subgroup PSL(2, ℝ) :=
  (slSubgroup Γ).map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))

@[simp]
theorem mem_slSubgroup {Γ : Subgroup (GL (Fin 2) ℝ)} {g : SL(2, ℝ)} :
    g ∈ slSubgroup Γ ↔ (g : GL (Fin 2) ℝ) ∈ Γ := Iff.rfl

theorem mem_pslSubgroup {Γ : Subgroup (GL (Fin 2) ℝ)} {p : PSL(2, ℝ)} :
    p ∈ pslSubgroup Γ ↔ ∃ g : SL(2, ℝ), (g : GL (Fin 2) ℝ) ∈ Γ ∧
      (g : PSL(2, ℝ)) = p := Iff.rfl

/-- A determinant-one general-linear matrix, as a special-linear matrix. -/
def detOneToSL (g : GL (Fin 2) ℝ) (hg : g.det = 1) : SL(2, ℝ) :=
  Matrix.SpecialLinearGroup.toGLKerEquiv.symm ⟨g, hg⟩

@[simp]
theorem toGL_detOneToSL (g : GL (Fin 2) ℝ) (hg : g.det = 1) :
    (detOneToSL g hg : GL (Fin 2) ℝ) = g := by
  exact congrArg Subtype.val
    (Matrix.SpecialLinearGroup.toGLKerEquiv.apply_symm_apply ⟨g, hg⟩)

theorem psl_smul_upperHalfPlane (g : SL(2, ℝ)) (z : ℍ) :
    (g : PSL(2, ℝ)) • z = (g : GL (Fin 2) ℝ) • z := by
  rw [UpperHalfPlane.pslMk_smul, ← Matrix.SpecialLinearGroup.toGL_smul]

theorem psl_smul_boundary (g : SL(2, ℝ)) (c : OnePoint ℝ) :
    (g : PSL(2, ℝ)) • c = (g : GL (Fin 2) ℝ) • c :=
  OnePoint.pslMk_smul g c

/-- Passing to the effective group does not change upper-half-plane orbits. -/
theorem psl_orbit_upperHalfPlane_iff (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne]
    (z w : ℍ) :
    (∃ p ∈ pslSubgroup Γ, p • z = w) ↔ ∃ g ∈ Γ, g • z = w := by
  constructor
  · rintro ⟨p, hp, hzw⟩
    obtain ⟨g, hg, rfl⟩ := mem_pslSubgroup.mp hp
    exact ⟨g, hg, (psl_smul_upperHalfPlane g z).symm.trans hzw⟩
  · rintro ⟨g, hg, hzw⟩
    let a := detOneToSL g (Subgroup.HasDetOne.det_eq hg)
    have ha : (a : GL (Fin 2) ℝ) = g := toGL_detOneToSL _ _
    refine ⟨(a : PSL(2, ℝ)), mem_pslSubgroup.mpr ⟨a, ?_, rfl⟩, ?_⟩
    · simpa only [ha] using hg
    · rw [psl_smul_upperHalfPlane, ha]
      exact hzw

/-- Passing to the effective group does not change boundary orbits. -/
theorem psl_orbit_boundary_iff (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne]
    (c d : OnePoint ℝ) :
    (∃ p ∈ pslSubgroup Γ, p • c = d) ↔ ∃ g ∈ Γ, g • c = d := by
  constructor
  · rintro ⟨p, hp, hcd⟩
    obtain ⟨g, hg, rfl⟩ := mem_pslSubgroup.mp hp
    exact ⟨g, hg, (psl_smul_boundary g c).symm.trans hcd⟩
  · rintro ⟨g, hg, hcd⟩
    let a := detOneToSL g (Subgroup.HasDetOne.det_eq hg)
    have ha : (a : GL (Fin 2) ℝ) = g := toGL_detOneToSL _ _
    refine ⟨(a : PSL(2, ℝ)), mem_pslSubgroup.mpr ⟨a, ?_, rfl⟩, ?_⟩
    · simpa only [ha] using hg
    · rw [psl_smul_boundary, ha]
      exact hcd

/-- Mathlib cusp points and effective-projective cusp points coincide. -/
theorem isCuspPoint_pslSubgroup_iff (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne]
    (c : OnePoint ℝ) : (pslSubgroup Γ).IsCuspPoint c ↔ IsCusp c Γ := by
  constructor
  · rintro ⟨p, hp, hpc⟩
    obtain ⟨a, ha, hpa⟩ := mem_pslSubgroup.mp p.property
    have hpar : (a : GL (Fin 2) ℝ).IsParabolic :=
      (Matrix.ProjectiveSpecialLinearGroup.isParabolic_mk_iff a).mp (hpa.symm ▸ hp)
    refine ⟨a, ha, hpar, ?_⟩
    rw [← psl_smul_boundary, hpa]
    exact hpc
  · rintro ⟨g, hg, hpar, hgc⟩
    let a := detOneToSL g (Subgroup.HasDetOne.det_eq hg)
    have ha : (a : GL (Fin 2) ℝ) = g := toGL_detOneToSL _ _
    refine ⟨⟨(a : PSL(2, ℝ)), mem_pslSubgroup.mpr ⟨a, ?_, rfl⟩⟩, ?_, ?_⟩
    · simpa only [ha] using hg
    · apply (Matrix.ProjectiveSpecialLinearGroup.isParabolic_mk_iff a).mpr
      simpa only [ha] using hpar
    · change (a : PSL(2, ℝ)) • c = c
      rw [psl_smul_boundary, ha]
      exact hgc

/-- The other cusps are exactly the projective cusps outside the infinity orbit. -/
theorem isOtherCusp_pslSubgroup_iff (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne]
    (c : OnePoint ℝ) :
    IsOtherCusp Γ c ↔ (pslSubgroup Γ).IsCuspPoint c ∧
      ¬ ∃ p ∈ pslSubgroup Γ, p • cuspInfty = c := by
  rw [IsOtherCusp, isCuspPoint_pslSubgroup_iff,
    psl_orbit_boundary_iff, not_exists]
  simp only [not_and]

/-- The special-linear preimage of the integral modular group is its real image. -/
theorem slSubgroup_SL2Z :
    slSubgroup 𝒮ℒ = (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (n := Fin 2)).range := by
  ext g
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, Matrix.SpecialLinearGroup.toGL_injective ?_⟩
    simpa only [Matrix.SpecialLinearGroup.mapGL, MonoidHom.comp_apply,
      algebraMap_int_eq] using ha
  · rintro ⟨a, rfl⟩
    exact ⟨a, rfl⟩

/-- The projective image of the integral modular group is TauCeti's standard image. -/
theorem pslSubgroup_SL2Z : pslSubgroup 𝒮ℒ = _root_.psl2zToPSL2R.range := by
  rw [pslSubgroup, slSubgroup_SL2Z]
  ext p
  constructor
  · rintro ⟨g, ⟨a, rfl⟩, rfl⟩
    exact ⟨(a : PSL(2, ℤ)), _root_.psl2zToPSL2R_mk a⟩
  · rintro ⟨p, rfl⟩
    obtain ⟨a, rfl⟩ := Quotient.exists_rep p
    exact ⟨Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) a, ⟨a, rfl⟩,
      (_root_.psl2zToPSL2R_mk a).symm⟩

/-- Commensurability survives passage to the effective projective action. -/
theorem pslSubgroup_commensurable {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hΓ : Subgroup.Commensurable Γ 𝒮ℒ) :
    Subgroup.Commensurable (pslSubgroup Γ) _root_.psl2zToPSL2R.range := by
  rw [← pslSubgroup_SL2Z]
  exact (hΓ.comap Matrix.SpecialLinearGroup.toGL).map
    (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))

/-- Moonshine groups satisfy the discreteness hypothesis of Fuchsian geometry. -/
theorem pslSubgroup_discrete {Γ : Subgroup (GL (Fin 2) ℝ)} {N : ℕ}
    (hΓ : IsMoonshineGroup Γ N) : DiscreteTopology (pslSubgroup Γ) := by
  exact (pslSubgroup_commensurable hΓ.2.2.2).discreteTopology_iff.mpr inferInstance

/-- Infinity is a genuine cusp of every moonshine group. -/
theorem isCusp_infty {Γ : Subgroup (GL (Fin 2) ℝ)} {N : ℕ}
    (hΓ : IsMoonshineGroup Γ N) : IsCusp cuspInfty Γ := by
  apply hΓ.2.2.2.isCusp_iff.mpr
  exact isCusp_SL2Z_iff'.mpr ⟨1, by simp [cuspInfty]⟩

end VOA.Moonshine.ConwayNorton.Geometry
