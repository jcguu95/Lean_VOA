/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
Authors: Fedor K. Popov
-/
import VOA.Maintained.Foundations.Foundations.FormalSeries
import VOA.Maintained.Foundations.Foundations.FormalCalculus
import VOA.Maintained.Foundations.Foundations.Locality
import VOA.Maintained.Foundations.Foundations.Parity
import VOA.Maintained.Foundations.Foundations.Expansion
import VOA.Maintained.Foundations.Foundations.IotaZExpansion
import VOA.Maintained.Foundations.Foundations.IteratedLaurent
import VOA.Maintained.Foundations.Foundations.Substitution
import VOA.Maintained.Foundations.Foundations.DeltaJump
import VOA.Maintained.Foundations.Foundations.FormalDist3
import VOA.Maintained.Foundations.Foundations.FormalDist4
import VOA.Maintained.Foundations.Foundations.FormalDist4Delta
import VOA.Maintained.Foundations.Foundations.FormalDist4DeltaContract
import VOA.Maintained.Foundations.Foundations.FormalDist4DeltaSupport
import VOA.Maintained.Foundations.Foundations.Virasoro
import VOA.Maintained.Foundations.Foundations.VirasoroModule
import VOA.Maintained.Foundations.Foundations.Lattices
import VOA.Maintained.Foundations.Foundations.LatticeCocycle
import VOA.Maintained.Foundations.Foundations.LatticeAlgebraTwisted
import VOA.Maintained.Foundations.Foundations.LatticeFinite
import VOA.Maintained.Foundations.Foundations.LatticeOrthoFrame
import VOA.Maintained.Foundations.Foundations.AffineLie
import VOA.Maintained.Foundations.Foundations.PBWBasis
import VOA.Maintained.Foundations.Foundations.PBWTheorem.VacuumBasis
import VOA.Maintained.Foundations.Foundations.RootDatum

/-!
# Foundations

The analytic-algebraic substrate for VOAs, plus the algebraic structures the main
examples are built from. Corresponds to Gannon §5.1.2 (formal power series) and the
prerequisite Chapters 1–3.

* `FormalSeries`   — the space `𝒲⟦z^±⟧` of formal distributions and algebraic
  summability/products (Gannon §5.1.2).
* `FormalCalculus` — the formal delta `δ(z)`, residues `Res_z`, modes `a₍ₘ₎`, the
  binomial convention `(z₁+z₂)ⁿ`, and the expansion map `ι_z` (5.1.2–5.1.5).
* `Locality`       — Proposition 5.1.2, mutual locality, the OPE and normal-ordered
  product (5.1.6).
* `Parity`         — the `ℤ/2` parity grading and the Koszul sign `ε` (Axis B of the
  super generalization).
* `Expansion`      — the two expansions `ι₁₂/ι₂₁` of `(z₁-z₂)ⁿ` and the δ-jump (5.1.2).
* `IteratedLaurent`— the `(z₁-z₂)ᴺ` cancellation on lower-truncated distributions (5.1.2).
* `Substitution`   — the substitution `z₁↦z₀+z₂` and its multiplicativity
  `subst((z₁-z₂)·f)=z₀·subst(f)` (5.1.2; the general-`n` `ι_z` multiplicativity).
* `Virasoro`       — the Witt and Virasoro algebras (§3.1.1–3.1.2, eq. (3.1.5)).
* `Lattices`       — even / positive-definite integral lattices and their group
  algebras (§1.2.1).
* `AffineLie`      — affine Kac–Moody algebras `ĝ` and the Sugawara construction
  (§3.2).
* `RootDatum`      — finite root datum, highest root, and affine-node generators
  for affine Kac–Moody integrability (§3.2).
-/
