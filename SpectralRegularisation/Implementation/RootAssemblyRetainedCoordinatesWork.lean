module


public import SpectralRegularisation.Implementation.RootAssemblyBasisProjectorsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyRetainedCoordinates
open Matrix
open NLARootAssemblyBasisProjectors
open scoped BigOperators

/-- Select the old eigenvectors in their actual retained order.  Only their lower
entries must vanish.  This construction does not order the other eigenvectors. -/
theorem restrict_columns {n p d : ℕ} (e : Fin p ↪ Fin n) (v : Fin n → ℂ)
    (T : Matrix (Fin p ⊕ Fin d) (Fin p ⊕ Fin d) ℂ)
    (Y : Matrix (Fin p ⊕ Fin d) (Fin n) ℂ) (Z : Matrix (Fin n) (Fin p ⊕ Fin d) ℂ)
    (hy : ∀ a i,Y (.inr a) (e i)=0) (hzy : Z*Y=1) (ht : T=Y*diagonal v*Z) :
    let X : Matrix (Fin p) (Fin p) ℂ := fun a i=>Y (.inl a) (e i)
    let W : Matrix (Fin p) (Fin p) ℂ := fun i a=>Z (e i) (.inl a)
    let R : Fin p → Matrix (Fin p) (Fin d) ℂ := fun i a b=>X a i*Z (e i) (.inr b)
    W*X=1 ∧ X*W=1 ∧ T.toBlocks₁₁=X*diagonal (v ∘ e)*W ∧
    ∀ i, let old : Matrix (Fin p ⊕ Fin d) (Fin p ⊕ Fin d) ℂ := fun a b=>Y a (e i)*Z (e i) b
         old=fromBlocks (P X W i) (R i) 0 0 ∧ old*T=v (e i) • old := by
  intro X W R
  have wx : W*X=1 := by
    ext i j
    have H:=congrFun (congrFun hzy (e i)) (e j)
    rw [Matrix.mul_apply]
    rw [Matrix.mul_apply] at H
    simpa [Fintype.sum_sum_type,X,W,hy,Matrix.one_apply] using H
  have xw : X*W=1 := mul_eq_one_comm.mp wx
  have left : T*Y=Y*diagonal v := by rw [ht,Matrix.mul_assoc _ Z Y,hzy,Matrix.mul_one]
  have right : Z*T=diagonal v*Z := by rw [ht,← Matrix.mul_assoc,← Matrix.mul_assoc,hzy,Matrix.one_mul]
  have gx : T.toBlocks₁₁*X=X*diagonal (v ∘ e) := by
    ext i j
    have H:=congrFun (congrFun left (.inl i)) (e j)
    rw [Matrix.mul_diagonal,Matrix.mul_apply]
    rw [Matrix.mul_diagonal,Matrix.mul_apply] at H
    simpa [Fintype.sum_sum_type,X,hy,Matrix.toBlocks₁₁] using H
  refine ⟨wx,xw,by rw [←gx,Matrix.mul_assoc,xw,Matrix.mul_one],?_⟩
  intro i
  dsimp only
  constructor
  · ext a b
    cases a <;> cases b <;> simp [Matrix.fromBlocks,P,X,W,R,hy]
  · ext a b
    change (∑ k, (Y a (e i)*Z (e i) k)*T k b)= v (e i)*(Y a (e i)*Z (e i) b)
    have H:=congrFun (congrFun right (e i)) b
    rw [Matrix.diagonal_mul] at H
    calc _ = Y a (e i)*(Z*T) (e i) b := by simp only [Matrix.mul_apply,Finset.mul_sum,mul_assoc]
         _ = _ := by rw [H];ring

end NLARootAssemblyRetainedCoordinates
end
