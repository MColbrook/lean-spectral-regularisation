module

public import SpectralRegularisation.Implementation.StructuredInverseDFSPreparationRootWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSNodeModel
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot NLAPositiveGramSchur NLAFastGramInverseAlgebra
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSGatherCall
open scoped ComplexOrder

def nodeValues (N w base : ℕ) (memory : ℕ → ℝ) (i : Fin N) : ℂ :=
  NLANodewiseQuotient.complexWord memory (inputNodes N w base+2*i.val)

/-- A mathematical certificate for the actual ordinary canonical node input.
The recursive program must construct the two children and discharge this
certificate for each; no child inverse or recursion trace is supplied here. -/
structure NodeInput (N w base : ℕ) (memory : ℕ → ℝ) : Prop where
  positive : (readRect memory base N N).PosDef
  displacement : diagonal (nodeValues N w base memory)*readRect memory base N N-
    readRect memory base N N*diagonal (nodeValues N w base memory) =
      readRect memory (inputU N w base) N w*readRect memory (inputV N w base) w N
  injective : Function.Injective (nodeValues N w base memory)

theorem split_diagonal (n : ℕ) (values : Fin (n+n) → ℂ) :
    splitMatrix n n (diagonal values) = fromBlocks
      (diagonal (fun i : Fin n => values (finSumFinEquiv (Sum.inl i)))) 0 0
      (diagonal (fun i : Fin n => values (finSumFinEquiv (Sum.inr i)))) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [splitMatrix,Matrix.submatrix,Matrix.diagonal_apply]

theorem split_rectangular_product (n w : ℕ) (U : Matrix (Fin (n+n)) (Fin w) ℂ)
    (V : Matrix (Fin w) (Fin (n+n)) ℂ) :
    splitMatrix n n (U*V) = U.submatrix finSumFinEquiv id*V.submatrix id finSumFinEquiv := by
  ext i j
  simp [splitMatrix,Matrix.submatrix,Matrix.mul_apply]

theorem split_displacement (n w : ℕ) (values : Fin (n+n) → ℂ) (A : CMatrix (n+n))
    (U : Matrix (Fin (n+n)) (Fin w) ℂ) (V : Matrix (Fin w) (Fin (n+n)) ℂ)
    (M B C D : CMatrix n) (U1 U2 : Matrix (Fin n) (Fin w) ℂ) (V1 V2 : Matrix (Fin w) (Fin n) ℂ)
    (hDisp : diagonal values*A-A*diagonal values = U*V)
    (hA : splitMatrix n n A = fromBlocks M B C D)
    (hU : U.submatrix finSumFinEquiv id = fromRows U1 U2)
    (hV : V.submatrix id finSumFinEquiv = fromCols V1 V2) :
    fromBlocks (diagonal (fun i : Fin n => values (finSumFinEquiv (Sum.inl i)))) 0 0
      (diagonal (fun i : Fin n => values (finSumFinEquiv (Sum.inr i))))*fromBlocks M B C D-
    fromBlocks M B C D*fromBlocks (diagonal (fun i : Fin n => values (finSumFinEquiv (Sum.inl i)))) 0 0
      (diagonal (fun i : Fin n => values (finSumFinEquiv (Sum.inr i)))) = fromRows U1 U2*fromCols V1 V2 := by
  have h := congrArg (splitMatrix n n) hDisp
  change splitMatrix n n (diagonal values*A)-splitMatrix n n (A*diagonal values) = splitMatrix n n (U*V) at h
  rw [split_mul,split_mul,split_diagonal,hA,split_rectangular_product,hU,hV] at h
  exact h

theorem canonical_u_split (n w base : ℕ) (memory : ℕ → ℝ) :
    (readRect memory (inputU (n+n) w base) (n+n) w).submatrix finSumFinEquiv id =
      fromRows (readRect memory (inputU (n+n) w base) n w)
        (readRect memory (inputU (n+n) w base+2*n*w) n w) := by
  funext i j
  rcases i with i|i
  · rfl
  · simp only [Matrix.submatrix,Matrix.fromRows_apply_inr]
    apply Complex.ext <;> dsimp [readRect]
    all_goals congr 1 <;> ring

theorem canonical_v_split (n w base : ℕ) (memory : ℕ → ℝ) :
    (readRect memory (inputV (n+n) w base) w (n+n)).submatrix id finSumFinEquiv =
      fromCols (stridedRect memory (inputV (n+n) w base) w (n+n) n)
        (stridedRect memory (inputV (n+n) w base+2*n) w (n+n) n) := by
  funext i j
  rcases j with j|j
  · rfl
  · simp only [Matrix.submatrix,Matrix.fromCols_apply_inr]
    apply Complex.ext <;> dsimp [readRect,stridedRect]
    all_goals congr 1 <;> ring

end NLAStructuredInverseDFSNodeModel
