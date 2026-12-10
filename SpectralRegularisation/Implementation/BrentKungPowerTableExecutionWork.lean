module

public import SpectralRegularisation.Implementation.BrentKungPowerTableInitializationWork
public import SpectralRegularisation.Implementation.BrentKungPowerTableLoopWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerTableExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
  NLABrentKungPowerTableProgram NLABrentKungPowerTableSetup NLABrentKungPowerTableData
  NLABrentKungPowerTableInitialization NLABrentKungPowerTableLoop

/-- From ordinary polynomial inputs, the fixed controller writes every modular
power through the supplied runtime step count. Initialization, repeated calls,
all address setup, guards and returns are included in the executed clock. -/
theorem powerTableProgram_correct (radix e steps sbase mbase table B : ℕ)
    (hk : 2≤radix) (he : 0<e) (hTable : table+tableWords e steps≤B)
    (hSource : sbase+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (hSourceSep : sbase+2*e≤table ∨ table+tableWords e steps≤sbase)
    (hModulusSep : mbase+2*(e+1)≤table ∨ table+tableWords e steps≤mbase)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hp : p.degree<(e : WithBot ℕ)) (s : MachineState) (hpc : s.pc=0)
    (hInput : Inputs e steps sbase mbase table B s)
    (hSourceWords : ∀ i<e,readComplex s.memory sbase i=p.coeff i)
    (hModulusWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (powerTableProgram radix) ticks s=some final ∧
      Halted (powerTableProgram radix) final ∧ final.pc=address radix 9 ∧
      ticks≤tableClock radix e steps ∧
      final.indices 0=e ∧ final.indices 1=steps+1 ∧ final.indices 16=table ∧
      final.indices 17=rowBase e table steps ∧
      final.indices 2740=NLABrentKungModularProductProgram.workspaceEnd radix e B ∧
      (∀ r<steps+1,∀ i<e,readComplex final.memory (rowBase e table r) i=
        (NLABrentKungPowerTableAlgebra.powerResidue M p r).coeff i) ∧
      (∀ i<e,readComplex final.memory sbase i=p.coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,(x<table ∨ table+tableWords e steps≤x) →
        (x<B ∨ NLABrentKungModularProductProgram.workspaceEnd radix e B≤x) →
        final.memory x=s.memory x) ∧
      (∀ r,2760≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  obtain ⟨ti,ready,hInit,hReadyPc,hReadyInv,hInitClock⟩ :=
    initialization_trace radix e steps sbase mbase table B he hSourceSep hModulusSep
      p M hM hDegree s hpc hInput hSourceWords hModulusWords
  obtain ⟨tl,done,hLoop,hDonePc,hDoneInv,hLoopClock⟩ :=
    iterate radix e steps sbase mbase table B hk he hTable hSource hModulus
      hSourceSep hModulusSep p M hM hDegree hp s steps 0 (by omega) ready hReadyPc hReadyInv
  let guarded := guardState radix done
  have hGuardPc : guarded.pc=address radix 8 := by
    simp only [guarded,guardState,hDoneInv.counter,hDoneInv.stepCount,lt_self_iff_false,if_false]
  let final := prepared radix 8 9 returnAssignments guarded
  have hReturn : execute (powerTableProgram radix) (returnAssignments.length+1) guarded=some final :=
    setup_execution radix 8 9 returnAssignments (by decide) rfl guarded hGuardPc
  obtain ⟨hCount,hRows,hBase,hLast⟩ := return_values {guarded with pc := 0}
  have hMemory : final.memory=done.memory := prepared_memory _ _ _ _ _
  have hFull : execute (powerTableProgram radix) (ti+tl+1+(returnAssignments.length+1)) s=some final := by
    rw [execute_add,execute_add,execute_add,hInit,Option.bind_some,hLoop,Option.bind_some,
      guard_execute radix done hDonePc,Option.bind_some,hReturn]
  refine ⟨_,final,hFull,root_halted radix final rfl,rfl,?_,
    hCount.trans hDoneInv.degree,hRows.trans hDoneInv.rows,hBase.trans hDoneInv.tableBase,
    hLast.trans hDoneInv.current,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold tableClock
    simp only [returnAssignments,List.length_cons,List.length_nil]
    omega
  · exact (prepared_index _ _ _ _ _ _ (by simp [returnAssignments,destination])).trans hDoneInv.workEnd
  · intro r hr i hi
    rw [hMemory]
    exact hDoneInv.rowsCorrect r (by omega) i hi
  · simpa only [hMemory] using hDoneInv.sourceWords
  · simpa only [hMemory] using hDoneInv.modulusWords
  · intro x hx hw
    rw [hMemory]
    exact hDoneInv.memoryFrame x hx hw
  · intro r hr
    exact (prepared_index _ _ _ _ _ _ (by simp [returnAssignments,destination];omega)).trans
      (hDoneInv.indexFrame r hr)
  · intro r hr
    exact (congrFun (prepared_registers radix 8 9 returnAssignments guarded) r).trans
      (hDoneInv.realFrame r hr)

end NLABrentKungPowerTableExecution
