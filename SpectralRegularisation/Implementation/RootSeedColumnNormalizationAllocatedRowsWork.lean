module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAllocatedPreludeWork
public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAllocatedGeometryWork

@[expose] public section

/-! Actual copied-column normalization and matching dual row updates.
The inverse identity forces every source column nonzero; no length,
nonzero-vector or future execution certificate is accepted as input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationAllocatedRows
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLAPolynomialDegree
  NLAMatrixMemoryRefinement NLARootSeedPhysicalGramVector NLAVectorProjectionEuclidean
  NLARootSeedColumnNormalizationAllocatedProgram NLARootSeedColumnNormalizationAllocatedCache
  NLARootSeedColumnNormalizationAllocatedState NLARootSeedColumnNormalizationAllocatedSSA
  NLARootSeedColumnNormalizationAlgebra

def rowsSources : List Program := [program rowsAssignments,
  NLARootSeedColumnNormalizationProgram.rowsProgram]

structure Result (front : ℕ) (initial final : MachineState) : Prop where
  cache : Cache initial final
  storage : Storage (initial.indices 0) front final
  frame : Frame front (front+8*(initial.indices 0*initial.indices 0)+2*initial.indices 0) initial final
  factor_positive : ∀ j : Fin (initial.indices 0),0 < final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j)
  factor_imaginary : ∀ j : Fin (initial.indices 0),final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j+1)=0
  right_words : ∀ i j : Fin (initial.indices 0),
    readComplex final.memory (front+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0*j) i=
      NLARootSeedColumnNormalization.sourceX initial i j/
        ((final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j):ℝ):ℂ)
  dual_words : ∀ i j : Fin (initial.indices 0),
    readMatrix final.memory (front+4*(initial.indices 0*initial.indices 0)) (initial.indices 0) i j=
      ((final.memory (front+8*(initial.indices 0*initial.indices 0)+2*i):ℝ):ℂ)*
        NLARootSeedColumnNormalization.sourceY initial i j
  column_window : ∀ j : Fin (initial.indices 0),
    (8/9:ℝ) ≤ ‖outputColumn (initial.indices 0) (front+2*(initial.indices 0*initial.indices 0)) final.memory j‖ ∧
      ‖outputColumn (initial.indices 0) (front+2*(initial.indices 0*initial.indices 0)) final.memory j‖ ≤ 1

theorem source_entry (n front : ℕ) (initial middle : MachineState)
    (h : NLARootSeedColumnNormalizationAllocatedPrelude.Result n front initial middle)
    (i j : Fin n) :
    readComplex middle.memory (front+2*n*j) i=
      readMatrix initial.memory (initial.indices 91084) n i j := by
  have he:=congrArg (fun v : EuclideanSpace ℂ (Fin n) => v i) (h.source_rows j)
  simpa [outputColumn,vector,matrixColumn,NLARootSeedDualRowsMeaning.readMatrix_entry] using he

theorem source_positive (front : ℕ) (initial middle : MachineState)
    (h : NLARootSeedColumnNormalizationAllocatedPrelude.Result (initial.indices 0) front initial middle)
    (hYX : NLARootSeedColumnNormalization.sourceY initial*NLARootSeedColumnNormalization.sourceX initial=1) :
    ∀ j,j < initial.indices 0 →
      0 < NLAVectorSquaredSumProgram.value (initial.indices 0) 1 (front+2*initial.indices 0*j) middle.memory := by
  intro j hj
  rw [value_norm]
  change 0 < ‖outputColumn (initial.indices 0) front middle.memory ⟨j,hj⟩‖^2
  rw [h.source_rows]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (source_column_nonzero initial hYX ⟨j,hj⟩))

theorem sqrt_value_column (n base : ℕ) (memory : ℕ → ℝ) (j : Fin n) :
    Real.sqrt (NLAVectorSquaredSumProgram.value n 1 (base+2*n*j) memory)=
      ‖outputColumn n base memory j‖ := by
  rw [value_norm]
  exact Real.sqrt_sq (norm_nonneg _)

theorem rows_correct (front : ℕ) (initial middle : MachineState)
    (hPrelude : NLARootSeedColumnNormalizationAllocatedPrelude.Result (initial.indices 0) front initial middle)
    (hYX : NLARootSeedColumnNormalization.sourceY initial*NLARootSeedColumnNormalization.sourceX initial=1) :
    ∃ ticks final,ChainExecution rowsSources middle ticks final ∧
      ticks ≤ 300*(initial.indices 0+1)^2+7 ∧ Result front initial final := by
  obtain ⟨ready,heS,hhS,hC,hS,hF,hM,hEq⟩:=setter_correct (initial.indices 0) front initial middle
    rowsAssignments (by simp) hPrelude.cache hPrelude.storage
  have hPorts : ready.indices 103020=initial.indices 0 ∧ ready.indices 103021=front ∧
      ready.indices 103022=front+2*(initial.indices 0*initial.indices 0) ∧
      ready.indices 103023=front+4*(initial.indices 0*initial.indices 0) ∧
      ready.indices 103024=front+8*(initial.indices 0*initial.indices 0) := by
    rw [hEq]
    exact rows_values (hPrelude.cache.transfer (fun _ _ => rfl)) rfl
      (hPrelude.storage.transfer (fun _ _ => rfl))
  have hP : ∀ j,j < initial.indices 0 →
      0 < NLAVectorSquaredSumProgram.value (initial.indices 0) 1
        (front+2*initial.indices 0*j) {ready with pc:=0}.memory := by
    intro j hj
    change 0 < NLAVectorSquaredSumProgram.value (initial.indices 0) 1
      (front+2*initial.indices 0*j) ready.memory
    rw [hM]
    exact source_positive front initial middle hPrelude hYX j hj
  obtain ⟨ticks,final,he,hh,_,ht,hR⟩:=NLARootSeedColumnNormalizationLoop.rowsProgram_correct
    (initial.indices 0) front (front+2*(initial.indices 0*initial.indices 0))
      (front+4*(initial.indices 0*initial.indices 0)) (front+8*(initial.indices 0*initial.indices 0))
      {ready with pc:=0} rfl hPorts.1 hPorts.2.1 hPorts.2.2.1 hPorts.2.2.2.1 hPorts.2.2.2.2
      (by omega) (by omega) (by omega) hP
  have hp : ∀ i,ProtectedIndex i → final.indices i=ready.indices i := by
    intro i hi
    have hb:=protected_bounds i hi
    exact hR.indices i hb.1 hb.2
  have hRaw : Frame front (front+8*(initial.indices 0*initial.indices 0)+2*initial.indices 0) ready final := by
    have h:=NLARootSeedColumnNormalizationAllocatedGeometry.raw_frame _ front {ready with pc:=0} final hR
    exact ⟨h.memory,h.indices,h.reals⟩
  have heS5 : execute (program rowsAssignments) 5 {middle with pc:=0}=some ready := by
    simpa only [assignment_lengths.2.2.2.1] using heS
  refine ⟨5+1+(ticks+1+0),final,?_,by omega,?_⟩
  · exact .cons _ _ middle ready final 5 _ heS5 hhS
      (.cons _ [] ready final final ticks 0 he hh (.nil final))
  · refine {
      cache:=hC.transfer hp
      storage:=hS.transfer hp
      frame:=hPrelude.frame.trans (hF.trans hRaw)
      factor_positive:=fun j => hR.factor_positive j j.is_lt
      factor_imaginary:=fun j => hR.factor_imaginary j j.is_lt
      right_words:=?_
      dual_words:=?_
      column_window:=?_}
    · intro i j
      have hw:=hR.right_words j j.is_lt i i.is_lt
      change readComplex final.memory _ _=readComplex ready.memory _ _/_ at hw
      rw [hM,source_entry _ _ _ _ hPrelude] at hw
      exact hw
    · intro i j
      rw [NLARootSeedDualRowsMeaning.readMatrix_entry,←row_word]
      have hw:=hR.dual_words i i.is_lt j j.is_lt
      change readComplex final.memory _ _=_*readComplex ready.memory _ _ at hw
      simp only [hM,row_word] at hw
      have hm:=congrArg (fun M : Matrix (Fin (initial.indices 0)) (Fin (initial.indices 0)) ℂ => M i j)
        hPrelude.dual_matrix
      rw [NLARootSeedDualRowsMeaning.readMatrix_entry,NLARootSeedDualRowsMeaning.readMatrix_entry] at hm
      rw [hm] at hw
      simpa only [row_word,NLARootSeedColumnNormalization.sourceY,
        NLARootSeedDualRowsMeaning.readMatrix_entry] using hw
    · intro j
      have hw:=hR.norm_window j j.is_lt
      simpa only [sqrt_value_column] using hw

end NLARootSeedColumnNormalizationAllocatedRows
end
