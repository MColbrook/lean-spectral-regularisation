module

public import SpectralRegularisation

@[expose] public section

noncomputable section
namespace NLAStructuredSchurSolves
open Matrix DeterministicSpectralRegularisation

/-- The upper-right solve has the existing Schur width. This identity is
used to materialize K*B from thin generators and disjoint original nodes. -/
theorem upper_right_displacement {m n w : ℕ} (M K D1 : CMatrix m) (D2 : CMatrix n)
    (B : Matrix (Fin m) (Fin n) ℂ) (U1 : Matrix (Fin m) (Fin w) ℂ)
    (V1 : Matrix (Fin w) (Fin m) ℂ) (V2 : Matrix (Fin w) (Fin n) ℂ)
    (hKM : K*M = 1) (hMK : M*K = 1)
    (hM : D1*M-M*D1 = U1*V1) (hB : D1*B-B*D2 = U1*V2) :
    D1*(K*B)-(K*B)*D2 = (K*U1)*(V2-V1*K*B) := by
  have hK := NLAStructuredCorrection.inverse_displacement_factors D1 D1 M K U1 V1 hMK hKM hM
  calc
    _ = (D1*K-K*D1)*B+K*(D1*B-B*D2) := by
      simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
      abel
    _ = (-(K*U1)*(V1*K))*B+K*(U1*V2) := by rw [hK,hB]
    _ = _ := by
      simp only [Matrix.neg_mul,Matrix.mul_sub,Matrix.mul_assoc]
      abel

/-- The lower-left solve has the same width; it needs no dense cubic
matrix multiplication once these factors are stored. -/
theorem lower_left_displacement {m n w : ℕ} (M K D1 : CMatrix m) (D2 : CMatrix n)
    (C : Matrix (Fin n) (Fin m) ℂ) (U1 : Matrix (Fin m) (Fin w) ℂ)
    (U2 : Matrix (Fin n) (Fin w) ℂ) (V1 : Matrix (Fin w) (Fin m) ℂ)
    (hKM : K*M = 1) (hMK : M*K = 1)
    (hM : D1*M-M*D1 = U1*V1) (hC : D2*C-C*D1 = U2*V1) :
    D2*(C*K)-(C*K)*D1 = (U2-C*K*U1)*(V1*K) := by
  have hK := NLAStructuredCorrection.inverse_displacement_factors D1 D1 M K U1 V1 hMK hKM hM
  calc
    _ = (D2*C-C*D1)*K+C*(D1*K-K*D1) := by
      simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
      abel
    _ = (U2*V1)*K+C*(-(K*U1)*(V1*K)) := by rw [hC,hK]
    _ = _ := by
      simp only [Matrix.neg_mul,Matrix.mul_neg,Matrix.sub_mul,Matrix.mul_assoc]
      abel

theorem inverse_left_generator {m n w : ℕ} (K : CMatrix m) (T : CMatrix n)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ)
    (U1 : Matrix (Fin m) (Fin w) ℂ) (U2 : Matrix (Fin n) (Fin w) ℂ) :
    NLAStructuredCorrection.schurBlockInverse K B C T*Matrix.fromRows U1 U2 =
      Matrix.fromRows (K*U1-(K*B)*(T*(U2-C*K*U1))) (T*(U2-C*K*U1)) := by
  simp [NLAStructuredCorrection.schurBlockInverse,Matrix.mul_assoc,
    Matrix.fromBlocks_mul_fromRows,sub_eq_add_neg,add_comm]

theorem inverse_right_generator {m n w : ℕ} (K : CMatrix m) (T : CMatrix n)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ)
    (V1 : Matrix (Fin w) (Fin m) ℂ) (V2 : Matrix (Fin w) (Fin n) ℂ) :
    Matrix.fromCols V1 V2*NLAStructuredCorrection.schurBlockInverse K B C T =
      Matrix.fromCols (V1*K-((V2-V1*K*B)*T)*(C*K)) ((V2-V1*K*B)*T) := by
  unfold NLAStructuredCorrection.schurBlockInverse
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
  simp only [Matrix.fromCols_mul_fromBlocks,mul_one,mul_zero,zero_mul,zero_add,add_zero,
    Matrix.neg_mul,Matrix.mul_neg]
  simp [Matrix.mul_assoc,sub_eq_add_neg,add_comm]

end NLAStructuredSchurSolves
