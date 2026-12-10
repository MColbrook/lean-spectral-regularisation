module

public import SpectralRegularisation.Implementation.RootBatchTrueSourceProjectorWork

@[expose] public section

/-! Extract the basis construction of NLASimpleSpectrumCertificate.exists_exact_simple_diagonalization
using the prescribed matched labels instead of choosing a new numbering. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open Matrix Polynomial Module DeterministicSpectralRegularisation NLASimpleSpectrumCertificate
  NLADegreeOneStationaryCount NLAResolventTrueVectors NLASpectralBounds NLAPolynomialProjectorBounds

theorem matched_basis {n : ℕ} (B : CMatrix n) (eigenvals : Fin n→ℂ)
    (hInjective : Function.Injective eigenvals)
    (hFactor : B.charpoly=∏ i,(Polynomial.X-Polynomial.C (eigenvals i))) :
    ∃ X W : CMatrix n,X*W=1 ∧ W*X=1 ∧ B=X*Matrix.diagonal eigenvals*W := by
  obtain ⟨v, hv⟩ := exists_eigenvector_family B eigenvals hFactor
  have hIndependent : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' B.toLin' eigenvals hInjective v hv
  let b : Basis (Fin n) ℂ (Fin n → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank' v hIndependent (by simp)
  have hb : ∀ j, b j = v j := by
    intro j
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v hIndependent (by simp)) j
  let b₀ := Pi.basisFun ℂ (Fin n)
  let X : CMatrix n := b₀.toMatrix b
  let W : CMatrix n := b.toMatrix b₀
  have hXW : X * W = 1 := Basis.toMatrix_mul_toMatrix_flip b₀ b
  have hWX : W * X = 1 := Basis.toMatrix_mul_toMatrix_flip b b₀
  have hX : ∀ i j, X i j = v j i := by
    intro i j
    simp [X, b₀, Basis.toMatrix_apply, hb]
  have hBX : B * X = X * Matrix.diagonal eigenvals := by
    ext i j
    rw [Matrix.mul_diagonal]
    have h := congrFun (hv j).apply_eq_smul i
    simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul, Matrix.mul_apply, hX, mul_comm] using h
  refine ⟨X,W,hXW,hWX,?_⟩
  calc
    B = B * (X * W) := by rw [hXW, Matrix.mul_one]
    _ = X * Matrix.diagonal eigenvals * W := by rw [← Matrix.mul_assoc, hBX]


theorem same_projector {n : ℕ} (B X W : CMatrix n) (μ : Fin n→ℂ)
    (inj : Function.Injective μ) (factor : B.charpoly=∏ i,(Polynomial.X-Polynomial.C (μ i)))
    (wx : W*X=1) (rep : B=X*Matrix.diagonal μ*W) (i : Fin n) :
    basisProjector X W i=polynomialProjector B μ i := by
  let c:=fun j=>X j i
  let r:=fun j=>W i j
  have pair : r ⬝ᵥ c=1:=by
    have e:=congrArg (fun A : CMatrix n=>A i i) wx
    simpa [r,c,Matrix.mul_apply,dotProduct] using e
  have nz : c≠0:=by intro zero;rw [zero,dotProduct_zero] at pair;exact zero_ne_one pair
  have bx : B*X=X*Matrix.diagonal μ:=by rw [rep,Matrix.mul_assoc,wx,Matrix.mul_one]
  have wb : W*B=Matrix.diagonal μ*W:=by rw [rep,←Matrix.mul_assoc,←Matrix.mul_assoc,wx,Matrix.one_mul]
  have right : B *ᵥ c=μ i • c:=by
    funext j
    have e:=congrArg (fun A : CMatrix n=>A j i) bx
    change (B*X) j i=(X*diagonal μ) j i at e
    rw [Matrix.mul_diagonal] at e
    simpa [c,Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm] using e
  have left : r ᵥ* B=μ i • r:=by
    funext j
    have e:=congrArg (fun A : CMatrix n=>A i j) wb
    change (W*B) i j=(diagonal μ*W) i j at e
    rw [Matrix.diagonal_mul] at e
    simpa [r,Matrix.mul_apply,Matrix.vecMul,dotProduct] using e
  have eq:=NLASpectralProjectorPairing.outerProduct_eq_pairing_smul_projector B μ inj factor i c r nz right left
  rw [pair,one_smul] at eq
  rw [←eq];ext a b;simp [c,r,Matrix.vecMulVec_apply]

theorem matched_pencil {n r s : ℕ} (D : SourceData n r s) (u v : Fin n→ℂ) :
    ∃ P : SimpleMatrixPencil n,P.B=D.B ∧ P.eigenvals=D.μ ∧ P.u=u ∧ P.v=v ∧
      ∀ i,basisProjector P.X P.W i=polynomialProjector D.B D.μ i := by
  have inj:=current_roots_injective D
  obtain ⟨X,W,xw,wx,rep⟩:=matched_basis D.B D.μ inj D.factor
  exact ⟨⟨D.B,X,W,D.μ,xw,wx,rep,inj,u,v⟩,rfl,rfl,rfl,rfl,same_projector D.B X W D.μ inj D.factor wx rep⟩

end NLARootBatch.Gather
end
