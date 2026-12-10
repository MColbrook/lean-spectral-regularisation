module


public import SpectralRegularisation.Implementation.RootAssemblyRetainedCoordinatesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyRetainedCoordinates
open Matrix NLARootAssemblyBasisProjectors
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

def cut {n m : ℕ} (hm : m≤n) : Fin m ⊕ Fin (n-m) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem cut_lower {n m : ℕ} (hm : m≤n) (j : Fin (n-m)) :
    m≤(cut hm (.inr j)).val := by
  change m≤m+j.val
  omega

/-- Convert the stored square matrices and the actual retained-column embedding to
the sum-indexed coordinates used by the block-assembly calculation. -/
theorem stored_coordinates {n m : ℕ} (hm : m≤n) (e : Fin m ↪ Fin n) (v : Fin n → ℂ)
    (T Y Z : CMatrix n) (hy : ∀ i (a : Fin n),m≤a.val → Y a (e i)=0)
    (hzy : Z*Y=1) (ht : T=Y*diagonal v*Z) :
    let q:=cut hm
    let B:=T.submatrix q q
    let X : CMatrix m:=fun a i=>Y (q (.inl a)) (e i)
    let W : CMatrix m:=fun i a=>Z (e i) (q (.inl a))
    let R : Fin m → Matrix (Fin m) (Fin (n-m)) ℂ:=fun i a b=>X a i*Z (e i) (q (.inr b))
    W*X=1 ∧ X*W=1 ∧ B.toBlocks₁₁=X*diagonal (v ∘ e)*W ∧
    ∀ i,let old:=(basisProjector Y Z (e i)).submatrix q q
        old=fromBlocks (P X W i) (R i) 0 0 ∧ old*B=v (e i) • old := by
  intro q B X W R
  let y:=Y.submatrix q id
  let z:=Z.submatrix id q
  have ly (a : Fin (n-m)) (i : Fin m) : y (.inr a) (e i)=0:=hy i _ (cut_lower hm a)
  have zy : z*y=1:=by
    change Z.submatrix id q*Y.submatrix q id=1
    rw [Matrix.submatrix_mul_equiv,hzy,Matrix.submatrix_id_id]
  have tm : B=y*diagonal v*z:=by
    let I:=Equiv.refl (Fin n)
    have h₁:=Matrix.submatrix_mul_equiv Y (diagonal v) q I id
    have h₂:=Matrix.submatrix_mul_equiv (Y*diagonal v) Z q I q
    change y*diagonal v=(Y*diagonal v).submatrix q id at h₁
    change (Y*diagonal v).submatrix q id*z=(Y*diagonal v*Z).submatrix q q at h₂
    exact (congrArg (fun M : CMatrix n=>M.submatrix q q) ht).trans (by rw [←h₂,←h₁])
  obtain ⟨wx,xw,g,h⟩:=restrict_columns e v B y z ly zy tm
  refine ⟨wx,xw,g,?_⟩
  intro i
  rw [←P_fin]
  exact h i

end NLARootAssemblyRetainedCoordinates
end
