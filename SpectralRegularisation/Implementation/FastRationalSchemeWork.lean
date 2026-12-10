module

public import SpectralRegularisation.Implementation.FastRationalMatrixBlockWork
public import SpectralRegularisation.Implementation.FixedRankMatrixSchemeWork

@[expose] public section

noncomputable section

namespace NLAFastRationalScheme

open OAI.MatrixMultiplication.Foundation
open OAI.MatrixMultiplication.AuxiliarySeparation NLAFixedRankMatrix
open scoped BigOperators

/-- The tensor's output coordinate is (column,row); the scheme uses (row,column).
    All three finite coefficient families remain rational. -/
theorem scheme_of_rankAtMost {q R : ℕ}
    (h : Tensor.RankAtMost (matrixMultiplicationTensor (K := ℚ) q q q) R) :
    Nonempty (Scheme q R) := by
  obtain ⟨a, b, c, hc⟩ := h
  refine ⟨{ a := fun r i j => a r (i,j)
            b := fun r k l => b r (k,l)
            c := fun r u v => c r (v,u)
            tensor_eq := ?_ }⟩
  intro i j k l u v
  have he := congrFun (congrFun (congrFun hc (i,j)) (k,l)) (v,u)
  simpa only [matrixMultiplicationTensor, Tensor.rankOne] using he

/-- One finite rational scheme, independent of the eventual input dimension.
    This is a mathematical certificate, not yet a uniform RAM cost theorem. -/
theorem exists_fast_rational_scheme : ∃ q R : ℕ, 2 ≤ q ∧ q ^ 2 ≤ R ∧
    (R : ℝ) < (q : ℝ) ^ (119 / 50 : ℝ) ∧ Nonempty (Scheme q R) := by
  obtain ⟨q, R, hq, hrank, hbound⟩ := NLAFastRationalMatrix.exists_fixed_rational_block
  exact ⟨q, R, hq, matrixMultiplication_rank_lower (by omega) hrank,
    hbound, scheme_of_rankAtMost hrank⟩

end NLAFastRationalScheme
