/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
Authors: Fedor K. Popov
-/
import VOA.Maintained.Foundations.Core.DeformationCentralModes
import VOA.Maintained.Foundations.Core.DeformationIteration
import VOA.Maintained.Foundations.Core.DeformationLiftedModes
import VOA.Maintained.Foundations.Core.DeformationPoleForm
import VOA.Maintained.Foundations.Core.DeformationReconstruction
import VOA.Maintained.Foundations.Core.DeformationCurrentModes

import VOA.Maintained.Foundations.Core.VertexAlgebra
import VOA.Maintained.Foundations.Core.VertexOperatorAlgebra
import VOA.Maintained.Foundations.Core.SuperVertexAlgebra
import VOA.Maintained.Foundations.Core.SuperVertexOperatorAlgebra
import VOA.Maintained.Foundations.Core.SuperGoddard
import VOA.Maintained.Foundations.Core.OPE
import VOA.Maintained.Foundations.Core.Identities
import VOA.Maintained.Foundations.Core.Fields
import VOA.Maintained.Foundations.Core.Goddard
import VOA.Maintained.Foundations.Core.BareVA
import VOA.Maintained.Foundations.Core.Dong
import VOA.Maintained.Foundations.Core.FieldOps
import VOA.Maintained.Foundations.Core.LocalSystem
import VOA.Maintained.Foundations.Core.FieldCombinatorics
import VOA.Maintained.Foundations.Core.LocalSystemBare
import VOA.Maintained.Foundations.Core.LocalSystemAction
import VOA.Maintained.Foundations.Core.FieldProductIterate
import VOA.Maintained.Foundations.Core.LocalSystemJacobi
import VOA.Maintained.Foundations.Core.LocalSystemRegular
import VOA.Maintained.Foundations.Core.DongSuper
import VOA.Maintained.Foundations.Core.DongSuperNeg
import VOA.Maintained.Foundations.Core.Reconstruction
import VOA.Maintained.Foundations.Core.ReconstructionExistence
import VOA.Maintained.Foundations.Core.SuperCovariant
import VOA.Maintained.Foundations.Core.SuperVOASubalgebra
import VOA.Maintained.Foundations.Core.SuperEvenPart
import VOA.Maintained.Foundations.Core.VOASubalgebraGenerated
import VOA.Maintained.Foundations.Core.SuperNearVOA
import VOA.Maintained.Foundations.Core.SuperReconstruction
import VOA.Maintained.Foundations.Core.Skew
import VOA.Maintained.Foundations.Core.FLM
import VOA.Maintained.Foundations.Core.WeakAssoc
import VOA.Maintained.Foundations.Core.SkewSymmetry
import VOA.Maintained.Foundations.Core.SuperSkew
import VOA.Maintained.Foundations.Core.SuperWeakAssoc
import VOA.Maintained.Foundations.Core.Commutativity
import VOA.Maintained.Foundations.Core.CommutativeRing
import VOA.Maintained.Foundations.Core.BilinearForm
import VOA.Maintained.Foundations.Core.InvariantFormSymmetry
import VOA.Maintained.Foundations.Core.InvariantFormFHL
import VOA.Maintained.Foundations.Core.LieAlgebraV1
import VOA.Maintained.Foundations.Core.V1LieAlgebra
import VOA.Maintained.Foundations.Core.Automorphism
import VOA.Maintained.Foundations.Core.GriessAutomorphism
import VOA.Maintained.Foundations.Core.AutFromGenerators
import VOA.Maintained.Foundations.Core.InnerAutomorphism
import VOA.Maintained.Foundations.Core.BorcherdsIdentity
import VOA.Maintained.Foundations.Core.Borcherds
import VOA.Maintained.Foundations.Core.SuperTranslationCovariance
import VOA.Maintained.Foundations.Core.SuperNthProduct
import VOA.Maintained.Foundations.Core.SuperBorcherdsIdentity
import VOA.Maintained.Foundations.Core.SuperBorcherds
import VOA.Maintained.Foundations.Core.InvariantFormDiagonal
import VOA.Maintained.Foundations.Core.InvariantFormPStep
import VOA.Maintained.Foundations.Core.InvariantFormFHLClosure
import VOA.Maintained.Foundations.Core.InvariantFormTranspose
import VOA.Maintained.Foundations.Core.InvariantFormCanonical
import VOA.Maintained.Foundations.Core.InvariantFormAdjoint
import VOA.Maintained.Foundations.Core.InvariantFormCanonicalFHL
import VOA.Maintained.Foundations.Core.InvariantFormCanonicalVir
import VOA.Maintained.Foundations.Core.InvariantFormCanonicalPStep
import VOA.Maintained.Foundations.Core.InvariantFormQPMatch
import VOA.Maintained.Foundations.Core.QuasiPrimaryDecomp
import VOA.Maintained.Foundations.Core.InvariantFormQPMatchGen
import VOA.Maintained.Foundations.Core.InvariantFormFHL2
import VOA.Maintained.Foundations.Core.InvariantFormDelimitation
import VOA.Maintained.Foundations.Core.Deformation
import VOA.Maintained.Foundations.Core.DeformedForm
import VOA.Maintained.Foundations.Core.QuotientVOA
import VOA.Maintained.Foundations.Core.BRSTCohomology
import VOA.Maintained.Foundations.Core.ScreeningKernel
import VOA.Maintained.Foundations.Core.SingularVector
import VOA.Maintained.Foundations.Core.TensorVOA
import VOA.Maintained.Foundations.Core.TensorFieldLift
import VOA.Maintained.Foundations.Core.InternalGradingOperator
import VOA.Maintained.Foundations.Core.WeightCommutatorField
import VOA.Maintained.Foundations.Core.DeformationGraded
import VOA.Maintained.Foundations.Core.WeightOneCohomology
import VOA.Maintained.Foundations.Core.InvariantFormRadical
import VOA.Maintained.Foundations.Core.GradedFormMatrix
import VOA.Maintained.Foundations.Core.JacobiLocal
import VOA.Maintained.Foundations.Core.RigidityBridge
import VOA.Maintained.Foundations.Core.SimpleImage
import VOA.Maintained.Foundations.Core.NonlinearConformal
import VOA.Maintained.Foundations.Core.NonlinearVirasoro
import VOA.Maintained.Foundations.Core.NonlinearZeta
import VOA.Maintained.Foundations.Core.NPExtension
import VOA.Maintained.Foundations.Core.NonlinearMR
import VOA.Maintained.Foundations.Core.VAPresentation
import VOA.Maintained.Foundations.Core.PresentationDoctrine
import VOA.Maintained.Foundations.Core.RealStructure
import VOA.Maintained.Foundations.Core.GoodFiltration
import VOA.Maintained.Foundations.Core.GoodFiltrationQuotient
import VOA.Maintained.Foundations.Core.GradedUnitarity
import VOA.Maintained.Foundations.Core.FlagMinors
import VOA.Maintained.Foundations.Core.MinorPivots
import VOA.Maintained.Foundations.Core.GlobalConformalTowers
import VOA.Maintained.Foundations.Core.HermitianSchur
import VOA.Maintained.Foundations.Core.RealSymmetricTwo
import VOA.Maintained.Foundations.Core.LinearFiltration
import VOA.Maintained.Foundations.Core.TranslationCovariant
import VOA.Maintained.Foundations.Core.GenuineVertexAlgebra

/-!
# Core theory (Phases 1–2)

The definitions and the easy consequences of the axioms (Gannon §5.1.3, §5.2.1).

* `PreVertexAlgebra`            — Definition 5.1.3(a): axioms VA1–VA5.
* `VertexOperatorAlgebra`    — Definition 5.1.3(b): conformal vector `ω`, axioms
  VOA1–VOA4; and the near-VOA of 5.1.3(c).
* `BorcherdsIdentity`        — the Jacobi identity (5.1.7a), the Borcherds identity
  (5.1.7b) and its specialisations: the commutator (5.1.7c) and iterate (5.1.7d)
  formulae.
* `Identities`               — the translation operator `T = L₋₁` (5.1.8),
  skew-symmetry `Y(u,z)v = e^{zT} Y(v,-z)u`, and the associativity/duality formulae
  (5.1.9).
* `Commutativity`            — Theorem 5.1.4: a commutative vertex algebra is the
  same as a commutative associative unital algebra with a derivation.
* `BilinearForm`             — the invariant bilinear form (5.1.11)–(5.1.12).
* `LieAlgebraV1`             — zero-modes `o(u)` and the Lie algebra structure on
  `𝒱₁` (§5.2.1).
* `Automorphism`             — `Aut(𝒱)`, inner automorphisms `exp(u₍₀₎)` (5.2.4).
* `WeightOneCohomology`      — Whitehead's second lemma `H²(𝔰𝔩₂,𝔰𝔩₂) = 0` as a finite
  computation, the weight-one Lie 2-cocycle of a graded first-order deformation
  (`Deform.weightOneCochain_mem_twoCocycle`), and the normalisation predicate
  `VertexOperatorAlgebra.WeightOneH2Vanishes` ([KQ] §6.2 / Linshaw–Qi eq. (3)).
-/
