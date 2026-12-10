module

public import SpectralRegularisation.Implementation.StructuredInverseArbitraryRootWork
public import SpectralRegularisation.Implementation.StructuredProductNumeratorClientWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceStructuredGramAlgebra
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot
open scoped ComplexConjugate ComplexOrder

def realNodes {n : ℕ} (a : Fin n → ℝ) : Fin n → ℂ := fun i => (a i:ℂ)

theorem real_diagonal_adjoint {n : ℕ} (a : Fin n → ℝ) :
    (diagonal (realNodes a))ᴴ=diagonal (realNodes a) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.conjTranspose_apply,Matrix.diagonal_apply,realNodes]
  · have h' : j≠i := Ne.symm h
    simp [Matrix.conjTranspose_apply,Matrix.diagonal_apply,h,h']

/-- The real auxiliary endpoints make the adjoint displacement exact, with
the negative sign in one actual thin factor. -/
theorem adjoint_displacement {n w : ℕ} (a b : Fin n → ℝ)
    (Y : Matrix (Fin n) (Fin n) ℂ) (U : Matrix (Fin n) (Fin w) ℂ) (V : Matrix (Fin w) (Fin n) ℂ)
    (h : diagonal (realNodes a)*Y-Y*diagonal (realNodes b)=U*V) :
    diagonal (realNodes b)*Yᴴ-Yᴴ*diagonal (realNodes a)=(-Vᴴ)*Uᴴ := by
  have hAdj := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => Mᴴ) h
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,real_diagonal_adjoint] at hAdj
  calc
    _ = -(Yᴴ*diagonal (realNodes a)-diagonal (realNodes b)*Yᴴ) := by abel
    _ = -(Vᴴ*Uᴴ) := by rw [hAdj]
    _ = _ := by rw [Matrix.neg_mul]

def stackRows {w n : ℕ} (A B : Matrix (Fin w) (Fin n) ℂ) : Matrix (Fin (w+w)) (Fin n) ℂ :=
  (fromRows A B).submatrix finSumFinEquiv.symm id

def leftGenerator {w n : ℕ} (T V : Matrix (Fin w) (Fin n) ℂ) : Matrix (Fin n) (Fin (w+w)) ℂ :=
  (stackRows (-V) T)ᴴ

def rightGenerator {w n : ℕ} (T V : Matrix (Fin w) (Fin n) ℂ) : Matrix (Fin (w+w)) (Fin n) ℂ :=
  stackRows T V

theorem stackRows_adjoint {w n : ℕ} (A B : Matrix (Fin w) (Fin n) ℂ) :
    (stackRows A B)ᴴ=((fromRows A B)ᴴ).submatrix id finSumFinEquiv.symm := rfl

theorem generator_product {w n : ℕ} (T V : Matrix (Fin w) (Fin n) ℂ) :
    leftGenerator T V*rightGenerator T V=(-Vᴴ)*T+Tᴴ*V := by
  rw [leftGenerator,rightGenerator,stackRows_adjoint]
  change ((fromRows (-V) T)ᴴ).submatrix (Equiv.refl (Fin n)) finSumFinEquiv.symm*
    (fromRows T V).submatrix finSumFinEquiv.symm (Equiv.refl (Fin n))=_
  rw [Matrix.submatrix_mul_equiv]
  change (fromRows (-V) T)ᴴ*fromRows T V=_
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_neg]

/-- A single skinny product T=UᴴY and two vertical stacks provide actual
Gram displacement generators of width exactly w+w, before inverse recursion. -/
theorem gram_displacement {n w : ℕ} (a b : Fin n → ℝ)
    (Y : Matrix (Fin n) (Fin n) ℂ) (U : Matrix (Fin n) (Fin w) ℂ) (V : Matrix (Fin w) (Fin n) ℂ)
    (h : diagonal (realNodes a)*Y-Y*diagonal (realNodes b)=U*V) :
    diagonal (realNodes b)*(Yᴴ*Y)-(Yᴴ*Y)*diagonal (realNodes b)=
      leftGenerator (Uᴴ*Y) V*rightGenerator (Uᴴ*Y) V := by
  rw [generator_product]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  exact NLAStructuredProductNumeratorClient.product_displacement
    (diagonal (realNodes b)) (diagonal (realNodes a)) (diagonal (realNodes b))
    Yᴴ Y (-Vᴴ) U Uᴴ V (adjoint_displacement a b Y U V h) h

/-- Ordinary row-major words at two successive equal-size row blocks are
exactly the finite-index row stack used by the Gram generator identities. -/
theorem readRect_row_split (memory : ℕ → ℝ) (base w n : ℕ) :
    (readRect memory base (w+w) n).submatrix finSumFinEquiv id=
      fromRows (readRect memory base w n) (readRect memory (base+2*w*n) w n) := by
  funext i j
  rcases i with i|i
  · rfl
  · simp only [Matrix.submatrix,Matrix.fromRows_apply_inr]
    apply Complex.ext <;> dsimp [readRect]
    all_goals congr 1 <;> ring

theorem stackRows_of_readRect_parts (memory : ℕ → ℝ) (base w n : ℕ)
    (A B : Matrix (Fin w) (Fin n) ℂ)
    (hA : readRect memory base w n=A) (hB : readRect memory (base+2*w*n) w n=B) :
    readRect memory base (w+w) n=stackRows A B := by
  have h := readRect_row_split memory base w n
  rw [hA,hB] at h
  funext i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin w ⊕ Fin w ≃ Fin (w+w)).surjective i
  change readRect memory base (w+w) n (finSumFinEquiv i) j=
    fromRows A B (finSumFinEquiv.symm (finSumFinEquiv i)) j
  rw [Equiv.symm_apply_apply]
  exact congrFun (congrFun h i) j

end NLASourceStructuredGramAlgebra
