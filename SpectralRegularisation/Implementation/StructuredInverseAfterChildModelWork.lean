module

public import SpectralRegularisation.Implementation.StructuredInverseAfterChildProgramWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseAfterChildModel
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot NLAStructuredInverseAfterChildProgram

def leftValues (d : Data) (memory : ℕ → ℝ) (i : Fin d.n) : ℂ :=
  NLANodewiseQuotient.complexWord memory (d.leftNodes+2*i.val)
def rightValues (d : Data) (memory : ℕ → ℝ) (i : Fin d.n) : ℂ :=
  NLANodewiseQuotient.complexWord memory (d.rightNodes+2*i.val)

/-- These are algebraic assertions about retained ordinary arrays. The full
recursive controller must derive them from its first phase and second child;
there is no supplied execution, diagonal, pivot or assembled-inverse witness. -/
structure AlgebraInputs (d : Data) (memory : ℕ → ℝ) : Prop where
  principal_displacement :
    diagonal (leftValues d memory)*readRect memory d.k d.n d.n-
      readRect memory d.k d.n d.n*diagonal (leftValues d memory) =
        -(readRect memory d.lu d.n d.w*readRect memory d.rv d.w d.n)
  upper_displacement :
    diagonal (leftValues d memory)*readRect memory d.p d.n d.n-
      readRect memory d.p d.n d.n*diagonal (rightValues d memory) =
        readRect memory d.lu d.n d.w*readRect memory d.vs d.w d.n
  lower_displacement :
    diagonal (rightValues d memory)*readRect memory d.q d.n d.n-
      readRect memory d.q d.n d.n*diagonal (leftValues d memory) =
        readRect memory d.us d.n d.w*readRect memory d.rv d.w d.n
  schur_displacement :
    diagonal (rightValues d memory)*readRect memory d.schur d.n d.n-
      readRect memory d.schur d.n d.n*diagonal (rightValues d memory) =
        readRect memory d.us d.n d.w*readRect memory d.vs d.w d.n
  child_left_inverse : readRect memory d.t d.n d.n*readRect memory d.schur d.n d.n = 1
  child_right_inverse : readRect memory d.schur d.n d.n*readRect memory d.t d.n d.n = 1

theorem synthetic_block_displacement {n w : ℕ} (D1 D2 K S P Q : CMatrix n)
    (LU US : Matrix (Fin n) (Fin w) ℂ) (RV VS : Matrix (Fin w) (Fin n) ℂ)
    (hK : D1*K-K*D1 = -(LU*RV)) (hP : D1*P-P*D2 = LU*VS)
    (hQ : D2*Q-Q*D1 = US*RV) (hS : D2*S-S*D2 = US*VS) :
    Matrix.fromBlocks D2 0 0 D1*Matrix.fromBlocks S Q P (-K)-
      Matrix.fromBlocks S Q P (-K)*Matrix.fromBlocks D2 0 0 D1 =
        Matrix.fromRows US LU*Matrix.fromCols VS RV := by
  have hNeg : D1*(-K)-(-K)*D1 = LU*RV := by
    calc
      _ = -(D1*K-K*D1) := by simp only [Matrix.mul_neg,Matrix.neg_mul];abel
      _ = _ := by rw [hK,neg_neg]
  simp only [Matrix.fromBlocks_multiply,Matrix.fromRows_mul_fromCols,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · exact congrFun (congrFun hS i) j
  · exact congrFun (congrFun hQ i) j
  · exact congrFun (congrFun hP i) j
  · exact congrFun (congrFun hNeg i) j

end NLAStructuredInverseAfterChildModel
