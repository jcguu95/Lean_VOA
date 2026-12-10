/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
Authors: Fedor K. Popov
-/
import VOA.Maintained.Characters.Modularity.OnePointFunctions
import VOA.Maintained.Characters.Modularity.SquareBracketWitt
import VOA.Maintained.Characters.Modularity.SquareBracketVirasoro
import VOA.Maintained.Characters.Modularity.GelfandFuks
import VOA.Maintained.Characters.Modularity.SquareBracketGrading
import VOA.Maintained.Characters.Modularity.Schwarzian
import VOA.Maintained.Characters.Modularity.ChiralBlock
import VOA.Maintained.Characters.Modularity.ZhuRecursion
import VOA.Maintained.Characters.Modularity.ChangeCoord
import VOA.Maintained.Characters.Modularity.EisensteinFormal
import VOA.Maintained.Characters.Modularity.SqWeightSpanning
import VOA.Maintained.Characters.Modularity.ZhuRecursionProof
import VOA.Maintained.Characters.Modularity.LambertSeries
import VOA.Maintained.Characters.Modularity.ZhuNormalization
import VOA.Maintained.Characters.Modularity.GradedTrace
import VOA.Maintained.Characters.Modularity.ZhuAssembly
import VOA.Maintained.Characters.Modularity.SquareBracketSubst
import VOA.Maintained.Characters.Modularity.ZhuTheorem
import VOA.Maintained.Characters.Modularity.ConvergenceBridge
import VOA.Maintained.Characters.Modularity.ExpLogBinomial
import VOA.Maintained.Characters.Modularity.ZhuCoefficientIdentity
import VOA.Maintained.Characters.Modularity.ZhuRecursionClose
import VOA.Maintained.Characters.Modularity.GrowthBound
import VOA.Maintained.Characters.Modularity.BlockSpanning
import VOA.Maintained.Characters.Modularity.ZhuBlockConditions
import VOA.Maintained.Characters.Modularity.MoonshineCorollary
import VOA.Maintained.Characters.Modularity.JFunction
import VOA.Maintained.Characters.Modularity.JacobiCharacter
import VOA.Maintained.Characters.Modularity.Twisted
import VOA.Maintained.Characters.Modularity.LiFiltration
import VOA.Maintained.Characters.Modularity.OrderedSpan
import VOA.Maintained.Characters.Modularity.BuhlSpanningProof
import VOA.Maintained.Characters.Modularity.OrderedMonomialBridge
import VOA.Maintained.Characters.Modularity.BuhlSpanningData
import VOA.Maintained.Characters.Modularity.C2Extraction
import VOA.Maintained.Characters.Modularity.BuhlSpanningC2
import VOA.Maintained.Characters.Modularity.TraceIndependence
import VOA.Maintained.Characters.Modularity.TraceNonvanish
import VOA.Maintained.Characters.Modularity.C2GradedVanishing
import VOA.Maintained.Characters.Modularity.TraceSpanningS
import VOA.Maintained.Characters.Modularity.SquareBracketC2
import VOA.Maintained.Characters.Modularity.BlockFiniteness
import VOA.Maintained.Characters.Modularity.JInvariantAnalytic
import VOA.Maintained.Characters.Modularity.TEigenInjective
import VOA.Maintained.Characters.Modularity.EisensteinBridge
import VOA.Maintained.Characters.Modularity.QEvalHolomorphic
import VOA.Maintained.Characters.Modularity.SerreDerivative
import VOA.Maintained.Characters.Modularity.QEvalConv
import VOA.Maintained.Characters.Modularity.EisensteinAnalytic
import VOA.Maintained.Characters.Modularity.QEvalLinear
import VOA.Maintained.Characters.Modularity.AnalyticBlock
import VOA.Maintained.Characters.Modularity.BlockSlash
import VOA.Maintained.Characters.Modularity.GradedBlock
import VOA.Maintained.Characters.Modularity.RhoS
import VOA.Maintained.Characters.Modularity.BlockDeterminacy
import VOA.Maintained.Characters.Modularity.JacobiZhu
import VOA.Maintained.Characters.Modularity.MoonshineFromBlocks
import VOA.Maintained.Characters.Modularity.OnePointGrowth
import VOA.Maintained.Characters.Modularity.OnePointDescent
import VOA.Maintained.Characters.Modularity.BlockSpace
import VOA.Maintained.Characters.Modularity.BlockRank
import VOA.Maintained.Characters.Modularity.BlockFiniteDim
import VOA.Maintained.Characters.Modularity.SlashAmbientObstruction
import VOA.Maintained.Characters.Modularity.SemisimpleTrace
import VOA.Maintained.Characters.Modularity.SymmetricFunctionals
import VOA.Maintained.Characters.Modularity.BlockZeroMode
import VOA.Maintained.Characters.Modularity.SqAmbientAssembly
import VOA.Maintained.Characters.Modularity.CuspFunctionalCount
import VOA.Maintained.Characters.Modularity.CuspDegeneration
import VOA.Maintained.Characters.Modularity.CuspLimit
import VOA.Maintained.Characters.Modularity.FormalSpecialization
import VOA.Maintained.Characters.Modularity.MinimalClosure
import VOA.Maintained.Characters.Modularity.BlockTranslation
import VOA.Maintained.Characters.Modularity.WedderburnSimples
import VOA.Maintained.Characters.Modularity.EisensteinCuspLimit
import VOA.Maintained.Characters.Modularity.GrowthClosure
import VOA.Maintained.Characters.Modularity.LevelOneStructure
import VOA.Maintained.Characters.Modularity.CuspPoint
import VOA.Maintained.Characters.Modularity.BlockRelSpanning
import VOA.Maintained.Characters.Modularity.AModBridge
import VOA.Maintained.Characters.Modularity.WedderburnAMod
import VOA.Maintained.Characters.Modularity.SimpleAModFinite
import VOA.Maintained.Characters.Modularity.LowestWeightExistence
import VOA.Maintained.Characters.Modularity.TraceGrowthReduction
import VOA.Maintained.Characters.Modularity.ZhuAlgebraFinite
import VOA.Maintained.Characters.Modularity.ZhuCount
import VOA.Maintained.Characters.Modularity.ZhuCountC2
import VOA.Maintained.Characters.Modularity.ConformalWeightChoice
import VOA.Maintained.Characters.Modularity.E46Point
import VOA.Maintained.Characters.Modularity.FamilyIndexing
import VOA.Maintained.Characters.Modularity.BlockRelSpanE
import VOA.Maintained.Characters.Modularity.BlockRelSpanTransport
import VOA.Maintained.Characters.Modularity.ZhuBlockCount
import VOA.Maintained.Characters.Modularity.BlockBoundC2
import VOA.Maintained.Characters.Modularity.SqAmbientRank
import VOA.Maintained.Characters.Modularity.CharIndependence
import VOA.Maintained.Characters.Modularity.LeadingCoeff
import VOA.Maintained.Characters.Modularity.BottomCharacter
import VOA.Maintained.Characters.Modularity.QEvalShift
import VOA.Maintained.Characters.Modularity.SqWeightNat
import VOA.Maintained.Characters.Modularity.CharIndependenceAMod
import VOA.Maintained.Characters.Modularity.Majorant
import VOA.Maintained.Characters.Modularity.SubexpClosure
import VOA.Maintained.Characters.Modularity.QEvalLinearity
import VOA.Maintained.Characters.Modularity.FibreIndependence
import VOA.Maintained.Characters.Modularity.ZhuModularityFibre
import VOA.Maintained.Characters.Modularity.IndicialRecursion
import VOA.Maintained.Characters.Modularity.IndicialGrowth
import VOA.Maintained.Characters.Modularity.OnePointODE
import VOA.Maintained.Characters.Modularity.ZhuModularityODE
import VOA.Maintained.Characters.Modularity.FormalODE
import VOA.Maintained.Characters.Modularity.QConvModule
import VOA.Maintained.Characters.Modularity.QExpansionBridge
import VOA.Maintained.Characters.Modularity.SubexpSeriesRing
import VOA.Maintained.Characters.Modularity.BlockRelSpanG
import VOA.Maintained.Characters.Modularity.FormalBlockFinite
import VOA.Maintained.Characters.Modularity.QDerivProductRule
import VOA.Maintained.Characters.Modularity.ZhuODEAssembly
import VOA.Maintained.Characters.Modularity.UniCollapse
import VOA.Maintained.Characters.Modularity.BlockSystem
import VOA.Maintained.Characters.Modularity.SystemGrowth
import VOA.Maintained.Characters.Modularity.BlockGrowth
import VOA.Maintained.Characters.Modularity.BlockFiniteEtingof
import VOA.Maintained.Characters.Modularity.AKModularODE
import VOA.Maintained.Characters.Modularity.AKUniformODE
import VOA.Maintained.Characters.Modularity.EisensteinRamanujan
import VOA.Maintained.Characters.Modularity.AKMLDE
import VOA.Maintained.Characters.Modularity.AKSl2Payoff
import VOA.Maintained.Characters.Modularity.ZhuModularityC2
import VOA.Maintained.Characters.Modularity.C2Corollaries
import VOA.Maintained.Characters.Modularity.AKZhuModularity
import VOA.Maintained.Characters.Modularity.AKSl2Instance
import VOA.Maintained.Characters.Modularity.HL0Scoped
import VOA.Maintained.Characters.Modularity.OmegaCentral
import VOA.Maintained.Characters.Modularity.RealizationAssembly
import VOA.Maintained.Characters.Modularity.AnFiniteDim
import VOA.Maintained.Characters.Modularity.Anm0FiniteDim
import VOA.Maintained.Characters.Modularity.RealizationCofinite
import VOA.Maintained.Characters.Modularity.ZhuModularitySurface
import VOA.Maintained.Characters.Modularity.StrictSpanning
import VOA.Maintained.Characters.Modularity.ZhuModularityGN
import VOA.Maintained.Characters.Modularity.GNLemma7
import VOA.Maintained.Characters.Modularity.ZhuModularityPinned
import VOA.Maintained.Characters.Modularity.GNWords
import VOA.Maintained.Characters.Modularity.GNInduction
import VOA.Maintained.Characters.Modularity.GNReach
import VOA.Maintained.Characters.Modularity.GNBlock
import VOA.Maintained.Characters.Modularity.GNStep
import VOA.Maintained.Characters.Modularity.GNSwap
import VOA.Maintained.Characters.Modularity.GNGradeZero
import VOA.Maintained.Characters.Modularity.GNHighHead
import VOA.Maintained.Characters.Modularity.GNSortingLink1
import VOA.Maintained.Characters.Modularity.GNLink0Closure
import VOA.Maintained.Characters.Modularity.GNLink2Representatives
import VOA.Maintained.Characters.Modularity.GNLink3Migration
import VOA.Maintained.Characters.Modularity.GNLink4RepeatedHead
import VOA.Maintained.Characters.Modularity.GNLevelOne
import VOA.Maintained.Characters.Modularity.GNBoundedReach
import VOA.Maintained.Characters.Modularity.GNProp8Closure
import VOA.Maintained.Characters.Modularity.GNProp8PBW
import VOA.Maintained.Characters.Modularity.ZhuStronglyRational
import VOA.Maintained.Characters.Modularity.ZhuModularityRational
import VOA.Maintained.Characters.Modularity.EisensteinSerreClosure
import VOA.Maintained.Characters.Modularity.MoonshineHauptmodul
import VOA.Maintained.Characters.Modularity.SqModeLinear
import VOA.Maintained.Characters.Modularity.SqGradedBlock
import VOA.Maintained.Characters.Modularity.SqModeWeight
import VOA.Maintained.Characters.Modularity.SqGradedBlockSlash
import VOA.Maintained.Characters.Modularity.SqSlashBridge
import VOA.Maintained.Characters.Modularity.GammaThetaStatement
import VOA.Maintained.Characters.Modularity.SlashSubgroup
import VOA.Maintained.Characters.Modularity.ThetaGroup
import VOA.Maintained.Characters.Modularity.PseudoTrace
import VOA.Maintained.Characters.Modularity.LogarithmicQSeries
import VOA.Maintained.Characters.Modularity.LogarithmicPseudoTraceRealization
import VOA.Maintained.Characters.Modularity.LogarithmicPseudoTraceBlock
import VOA.Maintained.Characters.Modularity.LogarithmicPseudoTraceRecursion
import VOA.Maintained.Characters.Modularity.TraceSpace
import VOA.Maintained.Characters.Modularity.SuperIntegral
import VOA.Maintained.Characters.Modularity.HalfIntegralGridFoundations
import VOA.Maintained.Characters.Modularity.SuperSpinQuasiLisseAlgebra
import VOA.Maintained.Characters.Modularity.ZhuModularityCanonical
import VOA.Maintained.Characters.Modularity.AKGradingInstance
import VOA.Maintained.Characters.Modularity.AKGradingTotal
import VOA.Maintained.Characters.Modularity.AKMLDEUnconditional

/-!
# Modularity

"The next four subsections mark a climax for the book" (Gannon §5.3.3). The graded
dimensions of the irreducible modules of a nice VOA carry a representation of
`SL₂(ℤ)`.

* `OnePointFunctions` — change-of-coordinate operators `T_f` and the Schwarzian
  (5.3.15), the squared modes `L[n]` (5.3.16), the torus partition function, and the
  `n`-point chiral blocks (5.3.17).
* `ZhuTheorem`        — **Zhu's modularity theorem 5.3.8**: a `C₂`-cofinite weakly
  rational VOA yields an `SL₂(ℤ)`-representation `ρ` on the span of one-point
  functions. The abstract `V♮`-type/hauptmodul implication is available; the concrete
  `χ_{V♮} = J` is proved in `VOA/Moonshine/` by a direct character computation, not through
  this theorem.
* `JacobiCharacter`   — Jacobi characters `χ^J_M(τ, v, w)` (Def 5.3.7) and their
  transformation law, Theorem 5.3.9 (5.3.20)–(5.3.21).
* `Twisted`           — `g`-twisted modules (5.3.22), the trace functions
  `𝒵(M, h; τ)` (5.3.23), orbifolds `𝒱^G` (proved to be VOAs), and Conjecture 5.3.10.
* `EisensteinAnalytic`/`QEvalLinear`/`AnalyticBlock`/`BlockSlash`/`GradedBlock`/`RhoS`/
  `BlockDeterminacy` — **the analytic half of Zhu's `S`-law**: `zhuGC j = (−B_{2j}/(2j)!)·E_{2j}`
  is Mathlib's modular form for `j ≥ 2` (`slashC_zhuGC`) and `(2πi)⁻²·G₂` for `j = 1`
  (`zhuGC_one`); the trace functions are honest holomorphic genus-one blocks
  (`torusOnePoint_isAnalyticBlock`); condition (ii) loses its `G₂` and condition (iii) becomes a
  **Serre-derivative equation** (`omega_serre`); hence the block space is `SL₂(ℤ)`-stable
  (`isGradedBlock_blockSlash`) and `TraceSpanning`/`zhu_modularity` follow from the single spanning
  statement `BlockSpannedByTraces` — or, on the cheaper route, from `SlashSpannedAtS`, the same
  statement for the `S`-slashes only (`Modularity/RhoS`).  `BlockDeterminacy` ports Zhu's finiteness
  to the analytic side, adds finite generation over the Eisenstein ring, `∂`-stability, and the
  identity theorem on the connected `imGT 0`; `OnePointGrowth`/`OnePointDescent` reduce the
  general-`v` growth datum to the `g + 1` `C₂`-generators (convolution preserves subexponential
  growth, so Zhu's `[−2]`-identity propagates it up the filtration); `BlockSpace`/`BlockRank` make
  the blocks a `ℂ`-space and show that, the trace blocks being independent,
  `BlockSpannedByTraces` **is** the numerical bound `dim_ℂ 𝔅 ≤ #Φ(𝒱)`
  (`blockSpannedByTraces_of_rank_le`, `zhu_modularity_of_finrank_le`);
  `MoonshineFromBlocks` reaches Gannon's Question 5.3.4 — for a holomorphic `c = 24` VOA the
  character is `SL₂(ℤ)`-invariant as soon as `dim 𝔅 ≤ 1`.
* `JacobiZhu` — the `A = T` slice of Theorem 5.3.9 (unconditional) and its `v = 0` slice (from
  Zhu's law), which pin the convention of `JacobiTransformation` from both sides.
* `ZhuRecursionClose` — Zhu's recursion `zhuRecursionPinned_holds` (with
  `ExpLogBinomial`, `ZhuCoefficientIdentity`); `ZhuBlockConditions` — the trace functions are
  genus-one conformal blocks (`torusOnePointHom_isFormalBlock`).
* `GrowthBound`       — the convergence wall reduced to Buhl's ordered spanning set;
  `LiFiltration`/`OrderedSpan`/`BuhlSpanningProof`/`OrderedMonomialBridge`/`BuhlSpanningData`/
  `C2Extraction`/`BuhlSpanningC2` — Li's `C₂`-filtration, the straightening (bubble-sort)
  theorem and the graded descent, delivering `orderedSpanningData_adjoint_of_C2Cofinite`
  (Gaberdiel–Neitzke for `𝒱` itself, **unconditional**) and `buhlSpanningOn_of_C2Cofinite`
  (the module case, modulo the finite lowest-weight bottom family of Buhl §3–4);
  `C2GradedVanishing` — `exists_grading_le_O₂`, Buhl's Remark 3.5 (`⊕_{i≥N}𝒱ᵢ ⊆ C₂(𝒱)`),
  stated without proof in his paper, proved here from the gradedness of `O₂`.
* `BlockSpanning`     — `zhu_modularity_of_spanning` for every `A ∈ SL₂(ℤ)` from the two named
  spanning data; `TraceIndependence` — `traceIndependent_of_tEigen_injective` discharges the
  *second* datum from the `T`-eigenvalues `e^{2πi(hᵢ−c/24)}` being distinct (Lagrange isolation
  applied to the moment equations `Σⱼ λⱼᵏ cⱼSⱼ = 0`), leaving `TraceSpanning` alone; `TraceNonvanish` — `traceIndependent_of_orderedSpanning`, the
  same with the nonvanishing hypothesis discharged from the growth bound (the character is
  nonzero at `τ = it` because its coefficients are dimensions with a positive leading one); `MoonshineCorollary` — Question 5.3.4 and `χ` `SL₂(ℤ)`-invariant for `V♮`-type VOAs.
-/
