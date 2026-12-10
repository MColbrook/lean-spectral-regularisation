module

public import SpectralRegularisation.Implementation.RootCandidateNormalizationBridgeWork
public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAllocatedRootWork

@[expose] public section

/-! The checked all-column normalization program also applies to arbitrary
nonzero candidate columns. Its physical dual-row scaling is retained,
but no inverse identity is asserted. All old memory and register frames,
actual transpose stages, positive factors and charged clocks remain. -/
noncomputable section
set_option autoImplicit false
namespace NLARootCandidateNormalizationStages
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler Matrix NLAPolynomialDegree
  NLAMatrixMemoryRefinement NLARootSeedPhysicalGramVector NLAVectorProjectionEuclidean
  NLARootSeedColumnNormalizationAllocatedProgram NLARootSeedColumnNormalizationAllocatedCache
  NLARootSeedColumnNormalizationAllocatedState NLARootSeedColumnNormalizationAllocatedSSA
  NLARootSeedColumnNormalizationAlgebra
open NLARootSeedColumnNormalizationAllocatedRows

theorem source_positive_nonzero (front : ℕ) (initial middle : MachineState)
    (h : NLARootSeedColumnNormalizationAllocatedPrelude.Result (initial.indices 0) front initial middle)
    (hNonzero : ∀ j : Fin (initial.indices 0),
      matrixColumn (initial.indices 0) (initial.indices 91084) initial.memory j≠0) :
    ∀ j : ℕ,j < initial.indices 0 →
      0<NLAVectorSquaredSumProgram.value (initial.indices 0) 1
        (front+2*initial.indices 0*j) middle.memory := by
  intro j hj
  rw [value_norm]
  change 0<‖outputColumn (initial.indices 0) front middle.memory ⟨j,hj⟩‖^2
  rw [h.source_rows]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hNonzero ⟨j,hj⟩))

theorem rows_correct_nonzero (front : ℕ) (initial middle : MachineState)
    (hPrelude : NLARootSeedColumnNormalizationAllocatedPrelude.Result (initial.indices 0) front initial middle)
    (hNonzero : ∀ j : Fin (initial.indices 0),
      matrixColumn (initial.indices 0) (initial.indices 91084) initial.memory j≠0) :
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
    exact source_positive_nonzero front initial middle hPrelude hNonzero j hj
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
      change NLAPolynomialDegree.readComplex final.memory _ _=NLAPolynomialDegree.readComplex ready.memory _ _/_ at hw
      rw [hM,source_entry _ _ _ _ hPrelude] at hw
      exact hw
    · intro i j
      rw [NLARootSeedDualRowsMeaning.readMatrix_entry,←row_word]
      have hw:=hR.dual_words i i.is_lt j j.is_lt
      change NLAPolynomialDegree.readComplex final.memory _ _=_*NLAPolynomialDegree.readComplex ready.memory _ _ at hw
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


end NLARootCandidateNormalizationStages
end
