module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAllocatedRowsWork

@[expose] public section

/-! Actual final transpose writes normalized right eigenvectors in row-major
matrix order. Copied dual rows and the exact positive factors survive it. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationAllocatedPost
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler Matrix NLAPolynomialDegree
  NLAMatrixMemoryRefinement NLARootSeedPhysicalGramVector
  NLARootSeedColumnNormalizationAllocatedProgram NLARootSeedColumnNormalizationAllocatedCache
  NLARootSeedColumnNormalizationAllocatedState NLARootSeedColumnNormalizationAllocatedSSA
  NLARootSeedColumnNormalizationAlgebra

def postSources : List Program := [program xTransposeAssignments,
  NLAOrdinaryRectangularTransposeProgram.transposeProgram]

structure Result (front : ℕ) (initial final : MachineState) : Prop where
  cache : Cache initial final
  storage : Storage (initial.indices 0) front final
  frame : Frame front (front+8*(initial.indices 0*initial.indices 0)+2*initial.indices 0) initial final
  factor_positive : ∀ j : Fin (initial.indices 0),0 < final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j)
  factor_imaginary : ∀ j : Fin (initial.indices 0),final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j+1)=0
  right_words : ∀ i j : Fin (initial.indices 0),
    readMatrix final.memory (front+6*(initial.indices 0*initial.indices 0)) (initial.indices 0) i j=
      NLARootSeedColumnNormalization.sourceX initial i j/
        ((final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j):ℝ):ℂ)
  dual_words : ∀ i j : Fin (initial.indices 0),
    readMatrix final.memory (front+4*(initial.indices 0*initial.indices 0)) (initial.indices 0) i j=
      ((final.memory (front+8*(initial.indices 0*initial.indices 0)+2*i):ℝ):ℂ)*
        NLARootSeedColumnNormalization.sourceY initial i j
  column_window : ∀ j : Fin (initial.indices 0),
    (8/9:ℝ) ≤ ‖matrixColumn (initial.indices 0) (front+6*(initial.indices 0*initial.indices 0)) final.memory j‖ ∧
      ‖matrixColumn (initial.indices 0) (front+6*(initial.indices 0*initial.indices 0)) final.memory j‖ ≤ 1

theorem post_correct (front : ℕ) (initial before : MachineState) (hn : 1 ≤ initial.indices 0)
    (hR : NLARootSeedColumnNormalizationAllocatedRows.Result front initial before) :
    ∃ ticks final,ChainExecution postSources before ticks final ∧
      ticks ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock (initial.indices 0) (initial.indices 0)+6 ∧
      Result front initial final := by
  obtain ⟨ready,heS,hhS,hC,hS,hF,hM,hEq⟩:=setter_correct (initial.indices 0) front initial before
    xTransposeAssignments (by simp) hR.cache hR.storage
  have hInput : NLAOrdinaryRectangularTransposeData.Inputs (initial.indices 0) (initial.indices 0)
      (front+2*(initial.indices 0*initial.indices 0)) (front+6*(initial.indices 0*initial.indices 0))
      {ready with pc:=0} := by
    rw [hEq]
    rcases final_transpose_values (hR.cache.transfer (fun _ _ => rfl)) rfl
      (hR.storage.transfer (fun _ _ => rfl)) with ⟨hr,hc,hs,ho⟩
    exact ⟨hr,hc,hs,ho⟩
  have hSeparate : NLARootSeedColumnTransposeExact.DisjointSpan (initial.indices 0) (initial.indices 0)
      (front+2*(initial.indices 0*initial.indices 0)) (front+6*(initial.indices 0*initial.indices 0)) := by
    right;exact ⟨by nlinarith,hn⟩
  obtain ⟨ticks,final,he,hh,ht,hT⟩:=
    NLARootSeedColumnNormalizationAllocatedTranspose.transpose_correct (initial.indices 0)
      (front+2*(initial.indices 0*initial.indices 0)) (front+6*(initial.indices 0*initial.indices 0)) front
      initial ready hC hS hInput hSeparate (by omega) (by nlinarith)
  have hFactors (j : Fin (initial.indices 0)) :
      final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j)=
        before.memory (front+8*(initial.indices 0*initial.indices 0)+2*j) := by
    rw [hT.memory _ (Or.inr (by nlinarith)),hM]
  have hImaginary (j : Fin (initial.indices 0)) :
      final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j+1)=0 := by
    rw [hT.memory _ (Or.inr (by nlinarith)),hM,hR.factor_imaginary]
  have hDual : readMatrix final.memory (front+4*(initial.indices 0*initial.indices 0)) (initial.indices 0)=
      readMatrix before.memory (front+4*(initial.indices 0*initial.indices 0)) (initial.indices 0) := by
    rw [NLARootSeedTriangularViews.readMatrix_prefix_eq (initial.indices 0) _
      (front+6*(initial.indices 0*initial.indices 0)) final.memory ready.memory
      (by nlinarith) (fun a ha => hT.memory a (Or.inl ha)),hM]
  have heS4 : execute (program xTransposeAssignments) 4 {before with pc:=0}=some ready := by
    simpa only [assignment_lengths.2.2.2.2.1] using heS
  refine ⟨4+1+(ticks+1+0),final,?_,by omega,?_⟩
  · exact .cons _ _ before ready final 4 _ heS4 hhS
      (.cons _ [] ready final final ticks 0 he hh (.nil final))
  · refine {
      cache:=hT.cache
      storage:=hT.storage
      frame:=hR.frame.trans (hF.trans hT.frame)
      factor_positive:=fun j => (hFactors j).symm ▸ hR.factor_positive j
      factor_imaginary:=hImaginary
      right_words:=?_
      dual_words:=?_
      column_window:=?_}
    · intro i j
      rw [hT.matrix,hM]
      change readMatrix before.memory (front+2*(initial.indices 0*initial.indices 0))
        (initial.indices 0) j i=_
      rw [NLARootSeedDualRowsMeaning.readMatrix_entry,←row_word,hR.right_words,hFactors]
    · intro i j
      rw [hDual,hR.dual_words,hFactors]
    · intro j
      rw [hT.columns,hM]
      exact hR.column_window j

end NLARootSeedColumnNormalizationAllocatedPost
end
