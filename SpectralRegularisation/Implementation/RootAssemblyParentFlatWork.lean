module


public import SpectralRegularisation.Implementation.RootAssemblyCoordinateNormWork
public import SpectralRegularisation.Implementation.RootAssemblyProjectorSumWork
public import SpectralRegularisation.Implementation.RootAssemblyReturnedChildOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyRetainedCoordinates
open Matrix DeterministicSpectralRegularisation NLARootAssemblyBasisProjectors
open scoped Matrix.Norms.L2Operator BigOperators

/-- Return from the split block coordinates to the original input index order. -/
def flatOutput {n : ℕ} {k : Type} (q : k ≃ Fin n) (A : CMatrix n) (M X W : Matrix k k ℂ)
    (v : k→ℂ) : Output n where
  perturbation:=M.submatrix q.symm q.symm-A
  eigenvalues:=v ∘ q.symm
  eigenbasis:=X.submatrix q.symm q.symm
  inverseEigenbasis:=W.submatrix q.symm q.symm

theorem flat_correct {n : ℕ} {k : Type} [Fintype k] [DecidableEq k] (hn : 2≤n)
    (q : k ≃ Fin n) (A : CMatrix n) (M X W : Matrix k k ℂ) (v : k→ℂ) (δ mass gaps : ℝ)
    (pert : ‖M-A.submatrix q q‖<δ) (xw : X*W=1) (wx : W*X=1) (diag : M=X*diagonal v*W)
    (inj : Function.Injective v) (hp : ∀ i j,i≠j → 1/‖v i-v j‖≤gaps) (hs : (∑ i,‖P X W i‖)≤mass) :
    let o:=flatOutput q A M X W v
    ‖o.perturbation‖<δ ∧ Function.Injective o.eigenvalues ∧ o.eigenbasis*o.inverseEigenbasis=1 ∧
    o.inverseEigenbasis*o.eigenbasis=1 ∧ A+o.perturbation=o.eigenbasis*diagonal o.eigenvalues*o.inverseEigenbasis ∧
    0<spectralGap (A+o.perturbation) ∧ eigenbasisConditionNumber (A+o.perturbation)/spectralGap (A+o.perturbation)≤mass*gaps := by
  intro o
  let rot:=fun L:Matrix k k ℂ=>L.submatrix q.symm q.symm
  have mul (B C:Matrix k k ℂ):rot B*rot C=rot (B*C):=Matrix.submatrix_mul_equiv B C q.symm q.symm q.symm
  have one:rot 1=1:=Matrix.submatrix_one_equiv q.symm
  have rdiag:rot (diagonal v)=diagonal (v ∘ q.symm):=Matrix.submatrix_diagonal_equiv v q.symm
  have back:rot (A.submatrix q q)=A:=by ext i j;simp [rot,Matrix.submatrix]
  have no (B:Matrix k k ℂ):‖rot B‖=‖B‖:=norm_reindex q.symm B
  have hpert:‖o.perturbation‖<δ:=by
    change ‖rot M-A‖<δ
    rw [←back]
    change ‖rot (M-A.submatrix q q)‖<δ
    rwa [no]
  have B:A+o.perturbation=rot M:=by change A+(rot M-A)=rot M;abel
  have hX:o.eigenbasis*o.inverseEigenbasis=1:=by change rot X*rot W=1;rw [mul,xw,one]
  have hW:o.inverseEigenbasis*o.eigenbasis=1:=by change rot W*rot X=1;rw [mul,wx,one]
  have hD:A+o.perturbation=o.eigenbasis*diagonal o.eigenvalues*o.inverseEigenbasis:=by
    rw [B]
    change rot M=rot X*diagonal (v ∘ q.symm)*rot W
    rw [←rdiag,mul,mul,diag]
  have hi:Function.Injective o.eigenvalues:=inj.comp q.symm.injective
  obtain ⟨pos,⟨i,j,ne,eq⟩,_⟩:=spectralGap_is_positive_minimum hn _ _ _ _ hW hD hi
  refine ⟨hpert,hi,hX,hW,hD,pos,?_⟩
  have lower:1/spectralGap (A+o.perturbation)≤gaps:=by
    rw [eq]
    exact hp _ _ (q.symm.injective.ne ne)
  have each (a:Fin n):‖basisProjector o.eigenbasis o.inverseEigenbasis a‖=‖P X W (q.symm a)‖:=by
    rw [←P_fin]
    exact no (P X W (q.symm a))
  have mass':(∑ a,‖basisProjector o.eigenbasis o.inverseEigenbasis a‖)≤mass:=by
    simp_rw [each]
    exact ((q.symm.sum_comp fun i=>‖P X W i‖)).le.trans hs
  have cond:=NLARootAssemblyProjectorSum.conditionNumber_le_sum_projector_norms _ _ _ _ hX hW hD
  have h0:0≤mass:=(Finset.sum_nonneg fun _ _=>norm_nonneg _).trans hs
  calc _ = eigenbasisConditionNumber (A+o.perturbation)*(1/spectralGap (A+o.perturbation)):=by ring
       _ ≤ mass*gaps:=mul_le_mul (cond.trans mass') lower (by positivity) h0

end NLARootAssemblyRetainedCoordinates
end
