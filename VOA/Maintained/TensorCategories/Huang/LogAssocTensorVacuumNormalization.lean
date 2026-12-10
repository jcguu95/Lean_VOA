import VOA.Maintained.TensorCategories.Huang.LogAssocTensorVacuumMaps
import VOA.Maintained.TensorCategories.Huang.LogAssocTensorVacuumLimit

/-! Genuine vacuum normalization for the constructed logarithmic
associator. Its true completed product–iterate identity and actual unit
creation coefficients determine the constant coefficient by convergence. -/
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1200000
namespace VOA.C2Rigid.LocalInjective
open VOA.LogTensor VOA.LogTensor.Pz VOA.Huang.LogAssocExpansion
open VOA.Huang.AssocExpansion
universe u
variable {V M N : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {W : VertexOperatorAlgebra V}
variable (hC2 : C2Cofinite W)
  (X : LogVModule W M) (Y : LogVModule W N)
  (hX : FinGen X.toWeakModule) (hY : FinGen Y.toWeakModule)

/-- Postcomposition can be absorbed before applying the creation-slice limit.
This generic lemma keeps the concrete tensor structure out of that reduction. -/
private theorem creation_constant_postcompose
    {M₁ M₂ M₃ M₄ M₅ M₆ : Type u}
    [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    [AddCommGroup M₃] [Module ℂ M₃] [AddCommGroup M₄] [Module ℂ M₄]
    [AddCommGroup M₅] [Module ℂ M₅] [AddCommGroup M₆] [Module ℂ M₆]
    (hC2 : C2Cofinite W)
    (N₁ : LogVModule W M₁) (N₂ : LogVModule W M₂) (N₃ : LogVModule W M₃)
    (N₄ : LogVModule W M₄) (N₅ : LogVModule W M₅) (N₆ : LogVModule W M₆)
    (hfg₁ : FinGen N₁.toWeakModule) (hfg₂ : FinGen N₂.toWeakModule)
    (hfg₃ : FinGen N₃.toWeakModule) (hfg₆ : FinGen N₆.toWeakModule)
    (hfg₅ : FinGen N₅.toWeakModule)
    (F : N₄.toWeakModule.Hom N₆.toWeakModule)
    (Y₃ : LogIntertwiningOperator N₅.toWeakModule N₃.toWeakModule N₄.toWeakModule)
    (Y₄ : LogIntertwiningOperator N₁.toWeakModule N₂.toWeakModule N₅.toWeakModule)
    (Y₀ : LogIntertwiningOperator N₁.toWeakModule N₃.toWeakModule N₆.toWeakModule)
    {a c : ℂ} {x : M₁} {v : M₂} {z : M₃}
    (hx : x∈N₁.weight a) (hv : v∈N₂.weight 0) (hz : z∈N₃.weight c)
    (hlog : ∀ n k,1≤k → Y₄.1 n k x v=0)
    (hcreation : ∀ (n : ℂ),(∀ j : ℕ,n≠-1-j) → Y₄.1 n 0 x v=0)
    (f : M₆ →ₗ[ℂ] ℂ) (β : ℂ)
    (heq : ∀ (r : ℝ),0<r → r<1 →
      completedLogIterate N₁ N₂ N₃ N₆ N₅ (postcompose F Y₃) Y₄
        (Complex.log r) 0 c β f x v ⟨z,hz⟩=
      f (pointEvaluationBlock N₁ N₃ N₆ Y₀
        (Complex.log (1+(r : ℂ))) a c β ⟨x,hx⟩ ⟨z,hz⟩)) :
    f (F.toLinearMap (Y₃.1 (a+c-β-1) 0 (Y₄.1 (-1) 0 x v) z))=
      f (Y₀.1 (a+c-β-1) 0 x z) := by
  change f ((postcompose F Y₃).1 (a+c-β-1) 0 (Y₄.1 (-1) 0 x v) z)=_
  exact creation_constant_of_completed_point_identity hC2 N₁ N₂ N₃ N₆ N₅
    hfg₁ hfg₂ hfg₃ hfg₆ hfg₅ (postcompose F Y₃) Y₄ Y₀
    hx hv hz hlog hcreation f β heq

/-- Generic creation normalization from a shifted associator identity and a
point-product collapse. All module carriers are parameters during checking. -/
private theorem creation_constant_from_shift_and_collapse
    {M₁ M₂ M₃ M₄ M₅ M₆ M₇ M₈ : Type u}
    [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    [AddCommGroup M₃] [Module ℂ M₃] [AddCommGroup M₄] [Module ℂ M₄]
    [AddCommGroup M₅] [Module ℂ M₅] [AddCommGroup M₆] [Module ℂ M₆]
    [AddCommGroup M₇] [Module ℂ M₇] [AddCommGroup M₈] [Module ℂ M₈]
    (hC2 : C2Cofinite W)
    (N₁ : LogVModule W M₁) (N₂ : LogVModule W M₂) (N₃ : LogVModule W M₃)
    (N₄ : LogVModule W M₄) (N₅ : LogVModule W M₅) (N₆ : LogVModule W M₆)
    (N₇ : LogVModule W M₇) (N₈ : LogVModule W M₈)
    (hfg₁ : FinGen N₁.toWeakModule) (hfg₂ : FinGen N₂.toWeakModule)
    (hfg₃ : FinGen N₃.toWeakModule) (hfg₆ : FinGen N₆.toWeakModule)
    (hfg₅ : FinGen N₅.toWeakModule)
    (A : N₄.toWeakModule.Hom N₇.toWeakModule)
    (g : N₇.toWeakModule.Hom N₆.toWeakModule)
    (Y₃ : LogIntertwiningOperator N₅.toWeakModule N₃.toWeakModule N₄.toWeakModule)
    (Y₄ : LogIntertwiningOperator N₁.toWeakModule N₂.toWeakModule N₅.toWeakModule)
    (Y₀ : LogIntertwiningOperator N₁.toWeakModule N₃.toWeakModule N₆.toWeakModule)
    (Y₁ : LogIntertwiningOperator N₁.toWeakModule N₈.toWeakModule N₇.toWeakModule)
    (Y₂ : LogIntertwiningOperator N₂.toWeakModule N₃.toWeakModule N₈.toWeakModule)
    {a b : ℂ} {x : M₁} {v : M₂} {y : M₃}
    (hx : x∈N₁.weight a) (hv : v∈N₂.weight 0) (hy : y∈N₃.weight b)
    (hlog : ∀ n k,1≤k → Y₄.1 n k x v=0)
    (hcreation : ∀ (n : ℂ),(∀ j : ℕ,n≠-1-j) → Y₄.1 n 0 x v=0)
    (f : M₆ →ₗ[ℂ] ℂ) (β : ℂ)
    (hassoc : ∀ t∈overlapDomain,
      completedLogProduct N₁ N₂ N₃ N₇ N₈ Y₁ Y₂
        (Complex.log (1+Complex.exp t)) 0 a β
        (f ∘ₗ g.toLinearMap) ⟨x,hx⟩ v y=
      completedLogIterate N₁ N₂ N₃ N₄ N₅ Y₃ Y₄ t 0 b β
        ((f ∘ₗ g.toLinearMap) ∘ₗ A.toLinearMap) x v ⟨y,hy⟩)
    (hcollapse : ∀ ell,
      completedLogProduct N₁ N₂ N₃ N₇ N₈ Y₁ Y₂ ell 0 a β
        (f ∘ₗ g.toLinearMap) ⟨x,hx⟩ v y=
      f (pointEvaluationBlock N₁ N₃ N₆ Y₀ ell a b β ⟨x,hx⟩ ⟨y,hy⟩)) :
    f ((VOA.Classification.COne.McRaeM1.homComp g A).toLinearMap (Y₃.1 (a+b-β-1) 0 (Y₄.1 (-1) 0 x v) y))=
      f (Y₀.1 (a+b-β-1) 0 x y) := by
  let F := VOA.Classification.COne.McRaeM1.homComp g A
  apply creation_constant_postcompose hC2 N₁ N₂ N₃ N₄ N₅ N₆
    hfg₁ hfg₂ hfg₃ hfg₆ hfg₅ F Y₃ Y₄ Y₀ hx hv hy hlog hcreation f β
  intro r hr0 hr1
  have hlogr : (Real.log r : ℂ)=Complex.log r := Complex.ofReal_log hr0.le
  have ht : Complex.log (r : ℂ)∈overlapDomain :=
    hlogr ▸ log_mem_overlapDomain (u := r) hr0 hr1
  have hα := hassoc (Complex.log r) ht
  rw [Complex.exp_log (by exact_mod_cast hr0.ne')] at hα
  have hcomp : ((f ∘ₗ g.toLinearMap) ∘ₗ A.toLinearMap)=f ∘ₗ F.toLinearMap := rfl
  have htransport := congrArg (fun h : M₄ →ₗ[ℂ] ℂ =>
    completedLogIterate N₁ N₂ N₃ N₄ N₅ Y₃ Y₄
      (Complex.log r) 0 b β h x v ⟨y,hy⟩) hcomp
  have hpost := completedLogIterate_postcompose N₁ N₂ N₃ N₄ N₅ N₆ F Y₃ Y₄
    (Complex.log r) 0 b β f x v ⟨y,hy⟩
  exact hpost.trans (htransport.symm.trans (hα.symm.trans (hcollapse (Complex.log (1+(r : ℂ))))))


/-- The actual long triangle path has the genuine vacuum constant
coefficient of the canonical tensor operator, with all other logs retained. -/
theorem tensorTriangleLong_vacuum_constant
    {a b : ℂ} {x : M} {y : N} (hx : x∈X.weight a) (hy : y∈Y.weight b)
    (β : ℂ) (f : RestrictedDual (tensorDual hC2 X Y hX hY).toGW →ₗ[ℂ] ℂ) :
    f ((tensorTriangleLongHom hC2 X Y hX hY).toLinearMap
      ((tensorIntertwiner hC2 (rightUnitTensor hC2 X hX) Y
        (tensorModule_finGen hC2 X (adjointModule W).toLog hX finGen_adjoint) hY).1
        (a+b-β-1) 0
        ((tensorIntertwiner hC2 X (adjointModule W).toLog hX finGen_adjoint).1 (-1) 0 x W.vacuum) y))=
      f ((tensorIntertwiner hC2 X Y hX hY).1 (a+b-β-1) 0 x y) := by
  let U := (adjointModule W).toLog
  let T := rightUnitTensor hC2 X hX
  let L := leftTripleModule hC2 X U hX finGen_adjoint Y hY
  let Q := tensorModule hC2 X Y hX hY
  let R := rightTripleModule hC2 X U hX finGen_adjoint Y hY
  let T₀ := leftUnitTensor hC2 Y hY
  let A := tensorAssociatorHom hC2 X U Y hX finGen_adjoint hY
  let g := tensorVacuumCollapseHom hC2 X Y hX hY
  have hT : FinGen T.toWeakModule := tensorModule_finGen hC2 X U hX finGen_adjoint
  have hQ : FinGen Q.toWeakModule := tensorModule_finGen hC2 X Y hX hY
  let ηL := tensorIntertwiner hC2 T Y hT hY
  let ηR := tensorIntertwiner hC2 X U hX finGen_adjoint
  let η := tensorIntertwiner hC2 X Y hX hY
  let η₁ := tensorIntertwiner hC2 X T₀ hX
    (tensorModule_finGen hC2 U Y finGen_adjoint hY)
  let η₂ := tensorIntertwiner hC2 U Y finGen_adjoint hY
  have hlog : ∀ n k,1≤k → ηR.1 n k x W.vacuum=0 := by
    intro n k hk
    exact tensorRightUnit_vacuum_positive_log_zero hC2 X hX n k (by omega) x
  have hcreation : ∀ (n : ℂ),(∀ j : ℕ,n≠-1-j) → ηR.1 n 0 x W.vacuum=0 := by
    intro n hn
    exact tensorRightUnit_vacuum_zero_of_no_index hC2 X hX n hn x
  change f ((VOA.Classification.COne.McRaeM1.homComp g A).toLinearMap
    (ηL.1 (a+b-β-1) 0 (ηR.1 (-1) 0 x W.vacuum) y))=
      f (η.1 (a+b-β-1) 0 x y)
  apply creation_constant_from_shift_and_collapse hC2 X U Y L T Q R T₀
    hX finGen_adjoint hY hQ hT A g ηL ηR η η₁ η₂
    hx adjoint_log_vacuum_mem_weight hy hlog hcreation f β
  · intro t ht
    have hα := tensorAssociatorHom_completed_shift (β := β) hC2 X U Y hX finGen_adjoint hY
      hx adjoint_log_vacuum_mem_weight hy (f ∘ₗ g.toLinearMap) ht 0
    simpa only [add_zero] using hα
  · intro ell
    exact tensorVacuumCollapse_completed_product hC2 X Y hX hY hx hy ell β f

end VOA.C2Rigid.LocalInjective
