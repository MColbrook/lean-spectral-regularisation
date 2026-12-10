module

public import SpectralRegularisation.Implementation.FastGramInverseAlgebraWork
public import SpectralRegularisation.Implementation.MatrixMemoryRefinementWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseBlockAlgebra
open Matrix DeterministicSpectralRegularisation NLAPositiveGramSchur NLAFastGramInverseAlgebra
open NLAMatrixMemoryRefinement
open scoped ComplexOrder

theorem split_readMatrix_blocks (memory : ℕ → ℝ) (base d : ℕ) :
    (splitMatrix d d (readMatrix memory base (d+d))).toBlocks₁₁ = readBlock memory base (d+d) d 0 0 ∧
    (splitMatrix d d (readMatrix memory base (d+d))).toBlocks₁₂ = readBlock memory base (d+d) d 0 1 ∧
    (splitMatrix d d (readMatrix memory base (d+d))).toBlocks₂₁ = readBlock memory base (d+d) d 1 0 ∧
    (splitMatrix d d (readMatrix memory base (d+d))).toBlocks₂₂ = readBlock memory base (d+d) d 1 1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;>
    simp [splitMatrix,Matrix.toBlocks₁₁,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,Matrix.toBlocks₂₂,
      Matrix.submatrix,readMatrix,readBlock,NLAMatrixBlockGather.complexWord] <;> constructor <;> congr 1 <;> ring

theorem split_readMatrix (memory : ℕ → ℝ) (base d : ℕ) :
    splitMatrix d d (readMatrix memory base (d+d)) = Matrix.fromBlocks
      (readBlock memory base (d+d) d 0 0) (readBlock memory base (d+d) d 0 1)
      (readBlock memory base (d+d) d 1 0) (readBlock memory base (d+d) d 1 1) := by
  obtain ⟨h00,h01,h10,h11⟩ := split_readMatrix_blocks memory base d
  rw [←h00,←h01,←h10,←h11,Matrix.fromBlocks_toBlocks]

theorem first_block_positive (memory : ℕ → ℝ) (base d : ℕ)
    (hA : (readMatrix memory base (d+d)).PosDef) :
    (readBlock memory base (d+d) d 0 0).PosDef := by
  have hSplit : (splitMatrix d d (readMatrix memory base (d+d))).PosDef :=
    hA.submatrix finSumFinEquiv.injective
  rw [split_readMatrix] at hSplit
  exact left_principal_posDef _ _ _ _ hSplit

theorem next_block_positive (memory : ℕ → ℝ) (base d : ℕ) (K : CMatrix d)
    (hA : (readMatrix memory base (d+d)).PosDef)
    (hK : K*readBlock memory base (d+d) d 0 0 = 1) :
    (readBlock memory base (d+d) d 1 1-
      (readBlock memory base (d+d) d 1 0*K)*readBlock memory base (d+d) d 0 1).PosDef := by
  have hSplit : (splitMatrix d d (readMatrix memory base (d+d))).PosDef :=
    hA.submatrix finSumFinEquiv.injective
  rw [split_readMatrix] at hSplit
  exact (next_pivot_positive _ _ _ _ _ hSplit hK).2

theorem assembled_memory_inverse (memory result : ℕ → ℝ) (base output d : ℕ) (K T : CMatrix d)
    (hK : K*readBlock memory base (d+d) d 0 0 = 1)
    (hT : T*(readBlock memory base (d+d) d 1 1-
      (readBlock memory base (d+d) d 1 0*K)*readBlock memory base (d+d) d 0 1) = 1)
    (hOutput : splitMatrix d d (readMatrix result output (d+d)) =
      assembleInverse K (readBlock memory base (d+d) d 0 1) (readBlock memory base (d+d) d 1 0) T) :
    readMatrix result output (d+d)*readMatrix memory base (d+d) = 1 ∧
      readMatrix memory base (d+d)*readMatrix result output (d+d) = 1 := by
  obtain ⟨hLeft,hRight⟩ := assembleInverse_correct _ K _ _ _ T hK hT
  have hLeftSplit : splitMatrix d d (readMatrix result output (d+d)*readMatrix memory base (d+d)) = 1 := by
    rw [split_mul,hOutput,split_readMatrix]
    exact hLeft
  have hRightSplit : splitMatrix d d (readMatrix memory base (d+d)*readMatrix result output (d+d)) = 1 := by
    rw [split_mul,hOutput,split_readMatrix]
    exact hRight
  constructor
  · have h := congrArg (mergeMatrix d d) hLeftSplit
    simpa only [merge_split,merge_one] using h
  · have h := congrArg (mergeMatrix d d) hRightSplit
    simpa only [merge_split,merge_one] using h

end NLAPositiveInverseBlockAlgebra
