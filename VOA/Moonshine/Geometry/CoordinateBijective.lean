/-
Copyright (c) 2026 The moonshine geometry contributors. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
-/
import VOA.Moonshine.Geometry.CuspExtension

/-!
# Bijectivity of the coordinate filled at cusp points

This is a set-theoretic bridge for the actual `filledCoordinate` on TauCeti's independently
defined cusp compactification. It separates the analytic assertions needed by the geometric
extension: injectivity on the ordinary quotient, injectivity on the cusp orbits, disjointness
of their values, and coverage of the sphere.
-/

noncomputable section

open Function MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint

namespace VOA.Moonshine.Geometry

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]

open Subgroup.CompactifiedQuotient

/-- Interior and cusp injectivity, together with disjoint ranges, give injectivity of the
specified filled coordinate. -/
theorem filledCoordinate_injective
    {F : orbitRel.Quotient Γ ℍ → ℂ} {v : Γ.CuspOrbit → OnePoint ℂ}
    (hF : Injective F) (hv : Injective v)
    (hdisjoint : ∀ p C, (F p : OnePoint ℂ) ≠ v C) :
    Injective (filledCoordinate F v) := by
  intro x y hxy
  cases x with
  | ofQuotient p =>
    cases y with
    | ofQuotient q =>
      exact congrArg ofQuotient (hF (OnePoint.coe_injective hxy))
    | ofCusp C => exact False.elim (hdisjoint p C hxy)
  | ofCusp C =>
    cases y with
    | ofQuotient p => exact False.elim (hdisjoint p C hxy.symm)
    | ofCusp D => exact congrArg ofCusp (hv hxy)

/-- Coverage by the interior range and the cusp values gives surjectivity of the same
filled coordinate. -/
theorem filledCoordinate_surjective
    {F : orbitRel.Quotient Γ ℍ → ℂ} {v : Γ.CuspOrbit → OnePoint ℂ}
    (hcover : ∀ w : OnePoint ℂ,
      (∃ p, (F p : OnePoint ℂ) = w) ∨ ∃ C, v C = w) :
    Surjective (filledCoordinate F v) := by
  intro w
  rcases hcover w with ⟨p, hp⟩ | ⟨C, hC⟩
  · exact ⟨ofQuotient p, hp⟩
  · exact ⟨ofCusp C, hC⟩

theorem filledCoordinate_bijective
    {F : orbitRel.Quotient Γ ℍ → ℂ} {v : Γ.CuspOrbit → OnePoint ℂ}
    (hF : Injective F) (hv : Injective v)
    (hdisjoint : ∀ p C, (F p : OnePoint ℂ) ≠ v C)
    (hcover : ∀ w : OnePoint ℂ,
      (∃ p, (F p : OnePoint ℂ) = w) ∨ ∃ C, v C = w) :
    Bijective (filledCoordinate F v) :=
  ⟨filledCoordinate_injective hF hv hdisjoint, filledCoordinate_surjective hcover⟩

/-- Coverage of finite complex values suffices when a specified cusp takes the value infinity. -/
theorem filledCoordinate_surjective_of_finite_cover
    {F : orbitRel.Quotient Γ ℍ → ℂ} {v : Γ.CuspOrbit → OnePoint ℂ}
    (Cinfty : Γ.CuspOrbit) (hinfty : v Cinfty = ∞)
    (hcover : ∀ w : ℂ, (∃ p, F p = w) ∨ ∃ C, v C = (w : OnePoint ℂ)) :
    Surjective (filledCoordinate F v) := by
  apply filledCoordinate_surjective
  intro w
  induction w using OnePoint.rec with
  | infty => exact Or.inr ⟨Cinfty, hinfty⟩
  | coe w =>
    rcases hcover w with ⟨p, hp⟩ | ⟨C, hC⟩
    · exact Or.inl ⟨p, congrArg (fun z : ℂ => (z : OnePoint ℂ)) hp⟩
    · exact Or.inr ⟨C, hC⟩

/-- The distinguished infinite cusp and injectivity of finite cusp values imply full
injectivity on cusp orbits. -/
theorem cuspValues_injective_of_distinguished_infty
    {v : Γ.CuspOrbit → OnePoint ℂ} (Cinfty : Γ.CuspOrbit) (hinfty : v Cinfty = ∞)
    (hfinite : ∀ C, C ≠ Cinfty → v C ≠ ∞)
    (hfinite_injective : ∀ C D, C ≠ Cinfty → D ≠ Cinfty → v C = v D → C = D) :
    Injective v := by
  intro C D hCD
  by_cases hC : C = Cinfty
  · subst C
    have hD : D = Cinfty := by
      by_contra hD
      exact hfinite D hD (hCD.symm.trans hinfty)
    exact hD.symm
  · by_cases hD : D = Cinfty
    · subst D
      exact False.elim (hfinite C hC (hCD.trans hinfty))
    · exact hfinite_injective C D hC hD hCD

/-- An interior coordinate never equals infinity. Therefore it suffices to rule out equality
with the finite values at the other cusps. -/
theorem interior_disjoint_cuspValues_of_distinguished_infty
    {F : orbitRel.Quotient Γ ℍ → ℂ} {v : Γ.CuspOrbit → OnePoint ℂ}
    (Cinfty : Γ.CuspOrbit) (hinfty : v Cinfty = ∞)
    (hnot_attained : ∀ p C, C ≠ Cinfty → (F p : OnePoint ℂ) ≠ v C) :
    ∀ p C, (F p : OnePoint ℂ) ≠ v C := by
  intro p C
  by_cases hC : C = Cinfty
  · subst C
    simpa only [hinfty] using OnePoint.coe_ne_infty (F p)
  · exact hnot_attained p C hC

/-- The usual analytic Hauptmodul endpoint has one infinite cusp, finite distinct values at
the other cusps, no cusp value in the interior range, and coverage of every complex value.
Those conditions prove bijectivity of the coordinate used in the geometric extension. -/
theorem filledCoordinate_bijective_of_distinguished_infty
    {F : orbitRel.Quotient Γ ℍ → ℂ} {v : Γ.CuspOrbit → OnePoint ℂ}
    (Cinfty : Γ.CuspOrbit) (hinfty : v Cinfty = ∞)
    (hF : Injective F)
    (hfinite : ∀ C, C ≠ Cinfty → v C ≠ ∞)
    (hfinite_injective : ∀ C D, C ≠ Cinfty → D ≠ Cinfty → v C = v D → C = D)
    (hnot_attained : ∀ p C, C ≠ Cinfty → (F p : OnePoint ℂ) ≠ v C)
    (hcover : ∀ w : ℂ, (∃ p, F p = w) ∨ ∃ C, v C = (w : OnePoint ℂ)) :
    Bijective (filledCoordinate F v) :=
  ⟨filledCoordinate_injective hF
      (cuspValues_injective_of_distinguished_infty Cinfty hinfty hfinite hfinite_injective)
      (interior_disjoint_cuspValues_of_distinguished_infty Cinfty hinfty hnot_attained),
    filledCoordinate_surjective_of_finite_cover Cinfty hinfty hcover⟩

end VOA.Moonshine.Geometry
