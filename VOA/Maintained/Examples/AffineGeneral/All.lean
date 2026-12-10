/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli
-/
import VOA.Maintained.Examples.AffineGeneral.VARec
import VOA.Maintained.Examples.AffineGeneral.LieData
import VOA.Maintained.Examples.AffineGeneral.Currents
import VOA.Maintained.Examples.AffineGeneral.Grading
import VOA.Maintained.Examples.AffineGeneral.SugawaraField
import VOA.Maintained.Examples.AffineGeneral.WordFields
import VOA.Maintained.Examples.AffineGeneral.SugawaraCurrentCov
import VOA.Maintained.Examples.AffineGeneral.SugawaraResidue
import VOA.Maintained.Examples.AffineGeneral.Reconstruction
import VOA.Maintained.Examples.AffineGeneral.Assembly
import VOA.Maintained.Examples.AffineGeneral.GradedFields
import VOA.Maintained.Examples.AffineGeneral.SugawaraEnergy
import VOA.Maintained.Examples.AffineGeneral.Virasoro
import VOA.Maintained.Examples.AffineGeneral.Sl3Instance
import VOA.Maintained.Examples.AffineGeneral.Casimir
import VOA.Maintained.Examples.AffineGeneral.Simple
import VOA.Maintained.Examples.AffineGeneral.WeightOne
import VOA.Maintained.Examples.AffineGeneral.SimpleQuotient
import VOA.Maintained.Examples.AffineGeneral.SimpleAffineQuotient
import VOA.Maintained.Examples.AffineGeneral.DeligneInstance
import VOA.Maintained.Examples.AffineGeneral.A2General
import VOA.Maintained.Examples.AffineGeneral.SlnSimple
import VOA.Maintained.Examples.AffineGeneral.CartanLatticeSimple
import VOA.Maintained.Examples.AffineGeneral.E8Dimension
import VOA.Maintained.Examples.AffineGeneral.E8Deligne
import VOA.Maintained.Examples.AffineGeneral.RootEnum
import VOA.Maintained.Examples.AffineGeneral.RootCounts
import VOA.Maintained.Examples.AffineGeneral.LatticeDeligne
import VOA.Maintained.Examples.AffineGeneral.LatticeKilling
import VOA.Maintained.Examples.AffineGeneral.LatticeNormalization
import VOA.Maintained.Examples.AffineGeneral.SCLie
import VOA.Maintained.Examples.AffineGeneral.SCSimple
import VOA.Maintained.Examples.AffineGeneral.G2Lie
import VOA.Maintained.Examples.AffineGeneral.F4Lie
import VOA.Maintained.Examples.AffineGeneral.E6Lie
import VOA.Maintained.Examples.AffineGeneral.SCLieData
import VOA.Maintained.Examples.AffineGeneral.E6LieData
import VOA.Maintained.Examples.AffineGeneral.Singular
import VOA.Maintained.Examples.AffineGeneral.SingularQuad
import VOA.Maintained.Examples.AffineGeneral.SCSingular
import VOA.Maintained.Examples.AffineGeneral.LiPresentation

/-!
# The universal affine VOA `V^k(𝔤)` for general `𝔤`

Umbrella for `VOA/AffineGeneral/`.  Main results: `VOA.AffineGeneral.affineVOA` (any Lie data),
`universalAffineVOA` / `killingAffineVOA` (every simple `𝔤`, no further hypotheses); concrete simple
`𝔤` = `sl_n` (`SlnSimple`) and the lattice algebras `a2Lie d4Lie e6Lie e7Lie e8Lie` (`CartanLatticeSimple`);
`dim 𝔢₈ = 248` (`E8Dimension`) and the Deligne case `E₈` on `L_{-6}(𝔢₈)` (`E8Deligne`);
root counts / dimensions of `D₄ E₆ E₇` (`RootCounts`) and their Deligne cases (`LatticeDeligne`);
the standard normalization `Killing/(2h∨)` (roots of length 2) for each (`LatticeNormalization`);
`𝔤₂` from checked structure constants (`SCLie`, `SCSimple`, `G2Lie`) and `𝔣₄` (`F4Lie`) with their
Deligne cases.
-/
