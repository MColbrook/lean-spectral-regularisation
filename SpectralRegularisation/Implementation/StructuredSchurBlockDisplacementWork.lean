module

public import SpectralRegularisation.Implementation.StructuredSchurSolvesWork

@[expose] public section

noncomputable section
namespace NLAStructuredSchurBlockDisplacement
open Matrix DeterministicSpectralRegularisation NLAStructuredSchurSolves

theorem block_relations {m n w : ℕ} (M D1 : CMatrix m) (D D2 : CMatrix n)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ)
    (U1 : Matrix (Fin m) (Fin w) ℂ) (U2 : Matrix (Fin n) (Fin w) ℂ)
    (V1 : Matrix (Fin w) (Fin m) ℂ) (V2 : Matrix (Fin w) (Fin n) ℂ)
    (hDisp : Matrix.fromBlocks D1 0 0 D2*Matrix.fromBlocks M B C D-
      Matrix.fromBlocks M B C D*Matrix.fromBlocks D1 0 0 D2 =
        Matrix.fromRows U1 U2*Matrix.fromCols V1 V2) :
    D1*M-M*D1 = U1*V1 ∧ D1*B-B*D2 = U1*V2 ∧
      D2*C-C*D1 = U2*V1 ∧ D2*D-D*D2 = U2*V2 := by
  simp only [Matrix.fromBlocks_multiply,Matrix.fromRows_mul_fromCols,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero] at hDisp
  refine ⟨?_,?_,?_,?_⟩
  · ext i j
    have h := congrArg (fun Q => Q (Sum.inl i) (Sum.inl j)) hDisp
    simpa using h
  · ext i j
    have h := congrArg (fun Q => Q (Sum.inl i) (Sum.inr j)) hDisp
    simpa using h
  · ext i j
    have h := congrArg (fun Q => Q (Sum.inr i) (Sum.inl j)) hDisp
    simpa using h
  · ext i j
    have h := congrArg (fun Q => Q (Sum.inr i) (Sum.inr j)) hDisp
    simpa using h

theorem upper_right_from_full_displacement {m n w : ℕ} (M K D1 : CMatrix m) (D D2 : CMatrix n)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ)
    (U1 : Matrix (Fin m) (Fin w) ℂ) (U2 : Matrix (Fin n) (Fin w) ℂ)
    (V1 : Matrix (Fin w) (Fin m) ℂ) (V2 : Matrix (Fin w) (Fin n) ℂ)
    (hKM : K*M = 1) (hMK : M*K = 1)
    (hDisp : Matrix.fromBlocks D1 0 0 D2*Matrix.fromBlocks M B C D-
      Matrix.fromBlocks M B C D*Matrix.fromBlocks D1 0 0 D2 =
        Matrix.fromRows U1 U2*Matrix.fromCols V1 V2) :
    D1*(K*B)-(K*B)*D2 = (K*U1)*(V2-V1*K*B) := by
  obtain ⟨hM,hB,hC,hD⟩ := block_relations M D1 D D2 B C U1 U2 V1 V2 hDisp
  exact upper_right_displacement M K D1 D2 B U1 V1 V2 hKM hMK hM hB

theorem lower_left_from_full_displacement {m n w : ℕ} (M K D1 : CMatrix m) (D D2 : CMatrix n)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ)
    (U1 : Matrix (Fin m) (Fin w) ℂ) (U2 : Matrix (Fin n) (Fin w) ℂ)
    (V1 : Matrix (Fin w) (Fin m) ℂ) (V2 : Matrix (Fin w) (Fin n) ℂ)
    (hKM : K*M = 1) (hMK : M*K = 1)
    (hDisp : Matrix.fromBlocks D1 0 0 D2*Matrix.fromBlocks M B C D-
      Matrix.fromBlocks M B C D*Matrix.fromBlocks D1 0 0 D2 =
        Matrix.fromRows U1 U2*Matrix.fromCols V1 V2) :
    D2*(C*K)-(C*K)*D1 = (U2-C*K*U1)*(V1*K) := by
  obtain ⟨hM,hB,hC,hD⟩ := block_relations M D1 D D2 B C U1 U2 V1 V2 hDisp
  exact lower_left_displacement M K D1 D2 C U1 U2 V1 hKM hMK hM hC

end NLAStructuredSchurBlockDisplacement
