module

public import SpectralRegularisation.Implementation.StructuredSchurSolvesWork
public import SpectralRegularisation.Implementation.PositiveGramSchurWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseBlockProducts
open Matrix DeterministicSpectralRegularisation NLAStructuredCorrection

/-- After the second inverse, P*T is materialized from two width-w factors;
no rank doubling or dense-square product is needed for this disjoint block. -/
theorem upper_product_displacement {m n w : ℕ} (D1 : CMatrix m) (D2 T : CMatrix n)
    (P : Matrix (Fin m) (Fin n) ℂ) (LU : Matrix (Fin m) (Fin w) ℂ)
    (US : Matrix (Fin n) (Fin w) ℂ) (VS : Matrix (Fin w) (Fin n) ℂ)
    (hP : D1*P-P*D2 = LU*VS)
    (hT : D2*T-T*D2 = -(T*US)*(VS*T)) :
    D1*(P*T)-(P*T)*D2 = (LU-P*(T*US))*(VS*T) := by
  calc
    _ = (D1*P-P*D2)*T+P*(D2*T-T*D2) := by
      simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
      abel
    _ = _ := by
      rw [hP,hT]
      simp only [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_neg,Matrix.neg_mul]
      abel

/-- The companion T*Q block has the same width. The negative sign belongs
to the final inverse block, and is not an extra generator input oracle. -/
theorem lower_product_displacement {m n w : ℕ} (D1 : CMatrix m) (D2 T : CMatrix n)
    (Q : Matrix (Fin n) (Fin m) ℂ) (RV : Matrix (Fin w) (Fin m) ℂ)
    (US : Matrix (Fin n) (Fin w) ℂ) (VS : Matrix (Fin w) (Fin n) ℂ)
    (hQ : D2*Q-Q*D1 = US*RV)
    (hT : D2*T-T*D2 = -(T*US)*(VS*T)) :
    D2*(T*Q)-(T*Q)*D1 = (T*US)*(RV-(VS*T)*Q) := by
  calc
    _ = (D2*T-T*D2)*Q+T*(D2*Q-Q*D1) := by
      simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
      abel
    _ = _ := by
      rw [hQ,hT]
      simp only [Matrix.mul_sub,Matrix.mul_assoc,Matrix.neg_mul]
      abel

/-- The actual Schur inverse has the displacement needed by both preceding
identities, established from its two-sided inverse identities. -/
theorem schur_inverse_displacement {n w : ℕ} (D S T : CMatrix n)
    (US : Matrix (Fin n) (Fin w) ℂ) (VS : Matrix (Fin w) (Fin n) ℂ)
    (hST : S*T = 1) (hTS : T*S = 1) (hS : D*S-S*D = US*VS) :
    D*T-T*D = -(T*US)*(VS*T) :=
  inverse_displacement_factors D D S T US VS hST hTS hS

/-- The correction (P*T)*Q has equal endpoint nodes. Its diagonal is
computed by the stored structured product program, while this formula gives
its two width-w numerator terms without a prepared correction matrix. -/
theorem correction_displacement {m n w : ℕ} (D1 : CMatrix m) (D2 : CMatrix n)
    (PT : Matrix (Fin m) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin m) ℂ)
    (UL : Matrix (Fin m) (Fin w) ℂ) (VR : Matrix (Fin w) (Fin n) ℂ)
    (US : Matrix (Fin n) (Fin w) ℂ) (RV : Matrix (Fin w) (Fin m) ℂ)
    (hPT : D1*PT-PT*D2 = UL*VR) (hQ : D2*Q-Q*D1 = US*RV) :
    D1*(PT*Q)-(PT*Q)*D1 = UL*(VR*Q)+(PT*US)*RV := by
  calc
    _ = (D1*PT-PT*D2)*Q+PT*(D2*Q-Q*D1) := by
      simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
      abel
    _ = _ := by rw [hPT,hQ];simp only [Matrix.mul_assoc]

theorem assembled_blocks_eq_schur {m n : ℕ} (K : CMatrix m) (T : CMatrix n)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ) :
    Matrix.fromBlocks (K+((K*B)*T)*(C*K)) (-((K*B)*T)) (-(T*(C*K))) T =
      schurBlockInverse K B C T := by
  rw [schurBlockInverse_blocks]
  simp only [Matrix.mul_assoc]

/-- Exact final assembly from the two actual child inverse contracts. This
is algebra for the forthcoming controller, not an execution/cost theorem. -/
theorem assembled_blocks_inverse {m n : ℕ} (M K : CMatrix m) (D T : CMatrix n)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ)
    (hKM : K*M = 1) (hTS : T*(D-(C*K)*B) = 1) :
    Matrix.fromBlocks (K+((K*B)*T)*(C*K)) (-((K*B)*T)) (-(T*(C*K))) T * Matrix.fromBlocks M B C D = 1 ∧
      Matrix.fromBlocks M B C D * Matrix.fromBlocks (K+((K*B)*T)*(C*K)) (-((K*B)*T)) (-(T*(C*K))) T = 1 := by
  rw [assembled_blocks_eq_schur]
  exact schurBlockInverse_correct M K B C D T hKM hTS

end NLAStructuredInverseBlockProducts
