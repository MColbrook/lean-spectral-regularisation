module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAllocatedStateWork
public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAlgebraWork
public import SpectralRegularisation.Implementation.RootSeedColumnTransposeExactWork

@[expose] public section

/-! Reuse the checked ordinary transpose once, retaining exact words, both
Euclidean views, all live allocation caches and complete outer frames. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationAllocatedTranspose
open DeterministicSpectralRegularisation Matrix NLAPolynomialDegree
  NLAMatrixMemoryRefinement NLARootSeedPhysicalGramVector
  NLARootSeedColumnNormalizationAllocatedProgram NLARootSeedColumnNormalizationAllocatedCache
  NLARootSeedColumnNormalizationAllocatedState NLARootSeedColumnNormalizationAlgebra

theorem matrix_transpose (n source destination : ℕ) (a b : ℕ → ℝ)
    (h : ∀ c,c < n → ∀ i,i < n →
      NLAToomStridedGather.complexWord b destination (n*c+i)=
        NLAToomStridedGather.complexWord a source (n*i+c)) :
    readMatrix b destination n=(readMatrix a source n)ᵀ := by
  ext i j
  change readMatrix b destination n i j=readMatrix a source n j i
  rw [NLARootSeedDualRowsMeaning.readMatrix_entry,NLARootSeedDualRowsMeaning.readMatrix_entry]
  simpa only [NLAToomStridedGather.complexWord,readComplex,Nat.mul_comm] using
    h i.val i.is_lt j.val j.is_lt

theorem transposed_columns (n source destination : ℕ) (a b : ℕ → ℝ)
    (h : ∀ c,c < n → ∀ i,i < n →
      NLAToomStridedGather.complexWord b destination (n*c+i)=
        NLAToomStridedGather.complexWord a source (n*i+c)) (j : Fin n) :
    matrixColumn n destination b j=outputColumn n source a j := by
  exact (transposed_rows n destination source b a
    (fun c hc i hi => (h i hi c hc).symm) j).symm

structure Result (n source output front : ℕ) (original initial final : MachineState) : Prop where
  cache : Cache original final
  storage : Storage n front final
  frame : Frame front (front+8*(n*n)+2*n) initial final
  memory : ∀ a,a < output ∨ output+2*n*n ≤ a → final.memory a=initial.memory a
  matrix : readMatrix final.memory output n=(readMatrix initial.memory source n)ᵀ
  rows : ∀ j : Fin n,outputColumn n output final.memory j=matrixColumn n source initial.memory j
  columns : ∀ j : Fin n,matrixColumn n output final.memory j=outputColumn n source initial.memory j

theorem transpose_correct (n source output front : ℕ) (original initial : MachineState)
    (hCache : Cache original initial) (hStorage : Storage n front initial)
    (hInput : NLAOrdinaryRectangularTransposeData.Inputs n n source output {initial with pc:=0})
    (hSeparate : NLARootSeedColumnTransposeExact.DisjointSpan n n source output)
    (hStart : front ≤ output) (hEnd : output+2*n*n ≤ front+8*(n*n)+2*n) :
    ∃ ticks final,execute NLAOrdinaryRectangularTransposeProgram.transposeProgram ticks
        {initial with pc:=0}=some final ∧
      Halted NLAOrdinaryRectangularTransposeProgram.transposeProgram final ∧
      ticks ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock n n ∧
      Result n source output front original initial final := by
  obtain ⟨ticks,final,he,hh,_,ht,_,_,_,_,hWords,hMemory,hIndices,hReals⟩:=
    NLARootSeedColumnTransposeExact.transposeProgram_correct n n source output hSeparate
      {initial with pc:=0} rfl hInput
  have hp : ∀ i,ProtectedIndex i → final.indices i=initial.indices i := by
    intro i hi
    exact hIndices i (by have hb:=protected_bounds i hi;omega)
  have hf : Frame front (front+8*(n*n)+2*n) initial final := by
    have hr : Frame front (front+8*(n*n)+2*n) {initial with pc:=0} final := by
      apply Frame.of_kernel hStart hEnd hMemory
      · intro i hi
        exact hIndices i (by unfold StableIndex at hi;omega)
      · intro i hi
        exact hReals i (by omega)
    exact ⟨hr.memory,hr.indices,hr.reals⟩
  refine ⟨ticks,final,he,hh,ht,?_⟩
  exact {
    cache:=hCache.transfer hp
    storage:=hStorage.transfer hp
    frame:=hf
    memory:=hMemory
    matrix:=matrix_transpose n source output initial.memory final.memory hWords
    rows:=transposed_rows n source output initial.memory final.memory hWords
    columns:=transposed_columns n source output initial.memory final.memory hWords}

end NLARootSeedColumnNormalizationAllocatedTranspose
end
