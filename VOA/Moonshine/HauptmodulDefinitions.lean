/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
Authors: Fedor K. Popov
-/
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.Periodic
import Mathlib.GroupTheory.Commensurable

/-!
# The analytic normalized Hauptmodul interface

These definitions are moved verbatim from `MoonshineCNStatement` while keeping
their fully qualified names and mathematical content. This module has only
Mathlib dependencies, so the geometric bridge can be used independently of
the construction of the moonshine module and the Conway–Norton proof.
-/

namespace VOA.Moonshine.ConwayNorton

open UpperHalfPlane Filter Topology CongruenceSubgroup
open scoped MatrixGroups Manifold

/-- The cusp `∞ ∈ ℙ¹(ℝ)`. -/
abbrev cuspInfty : OnePoint ℝ := OnePoint.infty

/-- `q = e^{2πiτ}`. -/
noncomputable def qPar (τ : ℍ) : ℂ := Function.Periodic.qParam 1 (τ : ℂ)

/-- `γ` has positive determinant and sends `∞` to `c`. -/
def SendsInftyTo (γ : GL (Fin 2) ℝ) (c : OnePoint ℝ) : Prop :=
  0 < (γ.det : ℝ) ∧ γ • cuspInfty = c

/-- `f` tends to `w` at the cusp `c`, uniformly on horoball neighbourhoods of `c`. -/
def HasCuspValue (f : ℍ → ℂ) (c : OnePoint ℝ) (w : ℂ) : Prop :=
  ∀ γ : GL (Fin 2) ℝ, SendsInftyTo γ c → Tendsto (fun τ : ℍ => f (γ • τ)) atImInfty (𝓝 w)

/-- `c` is a cusp of `Γ` that is not `Γ`-equivalent to `∞`. -/
def IsOtherCusp (Γ : Subgroup (GL (Fin 2) ℝ)) (c : OnePoint ℝ) : Prop :=
  IsCusp c Γ ∧ ∀ γ ∈ Γ, γ • cuspInfty ≠ c

/-- **Normalised Hauptmodul of a genus-zero group.**
`holomorphic`–`cuspFinite`: `f` is a modular function for `Γ` with a simple pole at `∞`, normalised as
`q⁻¹ + 0 + O(q)`, and finite at every other cusp.
`injective`–`surjective`: the induced map `X(Γ) → ℙ¹(ℂ)` is a bijection. -/
structure IsNormalizedHauptmodul (Γ : Subgroup (GL (Fin 2) ℝ)) (f : ℍ → ℂ) : Prop where
  holomorphic : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f
  invariant : ∀ γ ∈ Γ, ∀ τ : ℍ, f (γ • τ) = f τ
  normalized : Tendsto (fun τ : ℍ => f τ - (qPar τ)⁻¹) atImInfty (𝓝 0)
  cuspFinite : ∀ c, IsOtherCusp Γ c → ∃ w, HasCuspValue f c w
  injective : ∀ τ σ : ℍ, f τ = f σ → ∃ γ ∈ Γ, γ • τ = σ
  cuspValue_not_attained :
    ∀ c w, IsOtherCusp Γ c → HasCuspValue f c w → ∀ τ : ℍ, f τ ≠ w
  cuspValue_injective : ∀ c c' w, IsOtherCusp Γ c → IsOtherCusp Γ c' →
    HasCuspValue f c w → HasCuspValue f c' w → ∃ γ ∈ Γ, γ • c = c'
  surjective : ∀ w : ℂ, (∃ τ : ℍ, f τ = w) ∨ ∃ c, IsOtherCusp Γ c ∧ HasCuspValue f c w

/-- A genus-zero group (with a width-one cusp at `∞`): one that carries a normalised Hauptmodul. -/
def IsGenusZero (Γ : Subgroup (GL (Fin 2) ℝ)) : Prop :=
  ∃ f : ℍ → ℂ, IsNormalizedHauptmodul Γ f

/-- `Γ₀(N)` and `Γ₁(N)` inside `GL(2,ℝ)`. -/
abbrev gamma0GL (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := ((Gamma0 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))
abbrev gamma1GL (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := ((Gamma1 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

/-- A moonshine-type group: in `SL(2,ℝ)`, containing `Γ₀(N)`, commensurable with `SL(2,ℤ)`. -/
def IsMoonshineGroup (Γ : Subgroup (GL (Fin 2) ℝ)) (N : ℕ) : Prop :=
  0 < N ∧ Γ.HasDetOne ∧ gamma0GL N ≤ Γ ∧ Subgroup.Commensurable Γ 𝒮ℒ

end VOA.Moonshine.ConwayNorton
