module

public import SpectralRegularisation.Implementation.BrentKungLaurentTableInitializationWork
public import SpectralRegularisation.Implementation.BrentKungLaurentTableLoopWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentTableExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree Polynomial
  NLABrentKungLaurentTableProgram NLABrentKungLaurentTableSetup NLABrentKungLaurentTableData
  NLABrentKungLaurentTableInitialization NLABrentKungLaurentTableLoop

/-- The full runtime table is derived from the original ordinary q/M words.
Every row executes its own derivative and reciprocal preparation. -/
theorem rowTableProgram_correct (radix e rows source mbase output B : ℕ) (hk : 2≤radix) (he : 0<e)
    (hSource : source+tableWords e rows≤B) (hModulus : mbase+2*(e+1)≤B)
    (hOutput : output+tableWords e rows≤B)
    (hSourceSep : source+tableWords e rows≤output ∨ output+tableWords e rows≤source)
    (hModulusSep : mbase+2*(e+1)≤output ∨ output+tableWords e rows≤mbase)
    (q : ℕ → Polynomial ℂ) (M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hq : ∀ r<rows,(q r).degree<(e : WithBot ℕ)) (s : MachineState) (hpc : s.pc=0)
    (hInput : Inputs e rows source mbase output B s)
    (hQWords : ∀ r<rows,∀ i<e,readComplex s.memory (rowBase e source r) i=(q r).coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (rowTableProgram radix) ticks s=some final ∧
      Halted (rowTableProgram radix) final ∧ final.pc=address radix 6 ∧ ticks≤tableClock radix e rows ∧
      final.indices 0=e ∧ final.indices 1=rows ∧ final.indices 16=output ∧
      final.indices 17=NLABrentKungRawLaurentRowArena.arenaEnd radix e B ∧
      (∀ r<rows,∀ i<e,readComplex final.memory (rowBase e output r) i=(rowPolynomial e (q r) M).coeff i) ∧
      (∀ r<rows,∀ i<e,readComplex final.memory (rowBase e source r) i=(q r).coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,(x<output ∨ output+tableWords e rows≤x) →
        (x<B ∨ NLABrentKungRawLaurentRowArena.arenaEnd radix e B≤x) → final.memory x=s.memory x) ∧
      (∀ r,3160≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  let ready := prepared radix 0 1 (initialAssignments radix) s
  have hInit : execute (rowTableProgram radix) ((initialAssignments radix).length+1) s=some ready :=
    setup_execution radix 0 1 (initialAssignments radix) (by decide) rfl s (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
  have hReadyInv := initial_invariant radix e rows source mbase output B q M s hInput hQWords hMWords
  obtain ⟨tl,done,hLoop,hDonePc,hDoneInv,hLoopClock⟩ :=
    iterate radix e rows source mbase output B hk he hSource hModulus hOutput hSourceSep hModulusSep
      q M hM hDegree hq s rows 0 (by omega) ready rfl hReadyInv
  let guarded := guardState radix done
  have hGuardPc : guarded.pc=address radix 5 := by
    simp only [guarded,guardState,hDoneInv.counter,hDoneInv.rowCount,lt_self_iff_false,if_false]
  let final := prepared radix 5 6 returnAssignments guarded
  have hReturn : execute (rowTableProgram radix) (returnAssignments.length+1) guarded=some final :=
    setup_execution radix 5 6 returnAssignments (by decide) rfl guarded hGuardPc
  obtain ⟨hCount,hRows,hBase,hEnd⟩ := return_values {guarded with pc := 0}
  have hMemory : final.memory=done.memory := prepared_memory _ _ _ _ _
  have hTrace : execute (rowTableProgram radix)
      ((initialAssignments radix).length+1+tl+1+(returnAssignments.length+1)) s=some final := by
    rw [execute_add,execute_add,execute_add,hInit,Option.bind_some,hLoop,Option.bind_some,
      guard_execute radix done hDonePc,Option.bind_some,hReturn]
  refine ⟨_,final,hTrace,root_halted radix final rfl,rfl,?_,hCount.trans hDoneInv.degree,
    hRows.trans hDoneInv.rowCount,hBase.trans hDoneInv.outputBase,hEnd.trans hDoneInv.workEnd,
    ?_,?_,?_,?_,?_,?_⟩
  · unfold tableClock
    simp only [initialAssignments,returnAssignments,List.length_cons,List.length_nil]
    omega
  · simpa only [hMemory] using hDoneInv.rowsCorrect
  · simpa only [hMemory] using hDoneInv.sourceWords
  · simpa only [hMemory] using hDoneInv.modulusWords
  · intro x hx hw
    rw [hMemory]
    exact hDoneInv.memoryFrame x hx hw
  · intro r hr
    exact (prepared_index _ _ _ _ _ _ (by simp [returnAssignments,destination];omega)).trans (hDoneInv.indexFrame r hr)
  · intro r hr
    exact (congrFun (prepared_registers radix 5 6 returnAssignments guarded) r).trans (hDoneInv.realFrame r hr)

end NLABrentKungLaurentTableExecution
