module

public import SpectralRegularisation.Implementation.RootBaseExecutionWork

@[expose] public section

/-! Complete ordinary-input base endpoint and caller for the fixed18-entry
root code. The returned root product equals the input polynomial exactly.
Every source read, negation, store, test and metadata update is charged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBaseEndpoint
open Polynomial DeterministicSpectralRegularisation NLANaturalIndexCode
  NLAPolynomialDegree NLAComplexProjectionMemory NLARootBaseExecution

theorem ready_index_frame (s : MachineState) (i : ℕ) (hi : 3205 ≤ i) :
    (ready s).indices i=s.indices i := by
  change (run assignments s).indices i=s.indices i
  apply run_index_outside
  simp [assignments,destination]
  omega

theorem ready_stack_frame (s : MachineState) : (ready s).indices 5=s.indices 5 := by
  simp [ready,assignments,run,applyAssignment,value,destination]

theorem linear_register_frame (s : MachineState) (i : ℕ) (hi : 3 ≤ i) :
    (linearResult s).registers i=s.registers i := by
  simp [linearResult,Function.update_of_ne (by omega : i≠0),
    Function.update_of_ne (by omega : i≠1),Function.update_of_ne (by omega : i≠2)]

theorem baseProgram_correct (m source arena : ℕ) (hm : m ≤ 1) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (initial : MachineState) (hpc : initial.pc=0) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hWords : ∀ j < m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ ticks final,execute baseProgram ticks initial=some final ∧ Halted baseProgram final ∧
      ticks ≤ 17 ∧ final.pc=17 ∧ final.indices 18=m ∧ final.indices 19=arena ∧
      final.indices 20=arena+2*m ∧ ReadsComplex final.memory arena (outputRoots m p) ∧
      (outputRoots m p).length=m ∧ p=((outputRoots m p).map (fun z => X-C z)).prod ∧
      (∀ x,x < arena ∨ arena+2*m ≤ x → final.memory x=initial.memory x) ∧
      final.indices 5=initial.indices 5 ∧
      (∀ j,3205 ≤ j → final.indices j=initial.indices j) ∧
      (∀ j,3 ≤ j → final.registers j=initial.registers j) := by
  obtain ⟨hPrefix,hReadyPc⟩:=initial_prefix initial hpc
  obtain ⟨hZero,hSrc,hArena0,hCount,hOutput,hFront,hOne,hMemory,hReals⟩:=ready_values initial
  have hReadyM : (ready initial).indices 0=m := hZero.trans hM
  have hReadySource : (ready initial).indices 15=source := hSrc.trans hSource
  have hReadyArena : (ready initial).indices 17=arena := hArena0.trans hArena
  have hReadyCount : (ready initial).indices 18=m := hCount.trans hM
  have hReadyOutput : (ready initial).indices 19=arena := hOutput.trans hArena
  have hReadyFront : (ready initial).indices 20=arena+2*m := by rw [hFront,hM,hArena]
  obtain ⟨hLength,hFactor⟩:=outputRoots_factorization m hm p hMonic hDegree
  have hCases : m=0 ∨ m=1 := by omega
  rcases hCases with h0|h1
  · let final : MachineState := {ready initial with pc:=17}
    have hTail:=zero_tail (ready initial) hReadyPc (hReadyM.trans h0) hOne
    refine ⟨8,final,?_,program_halted final rfl,by decide,rfl,
      hReadyCount,hReadyOutput,hReadyFront,?_,hLength,hFactor,?_,ready_stack_frame initial,?_,?_⟩
    · rw [show 8=7+1 from rfl,execute_add,hPrefix,Option.bind_some]
      exact hTail
    · intro j hj
      simp [outputRoots,h0] at hj
    · intro x _
      exact congrFun hMemory x
    · exact ready_index_frame initial
    · intro j _
      exact congrFun hReals j
  · let final := linearResult (ready initial)
    have hTail:=linear_tail (ready initial) hReadyPc (hReadyM.trans h1) hOne
    have hCoeff : readComplex (ready initial).memory source 0=p.coeff 0 := by
      rw [hMemory]
      exact hWords 0 (by omega)
    have hRe : (ready initial).memory source=(p.coeff 0).re := by
      simpa [readComplex] using congrArg Complex.re hCoeff
    have hIm : (ready initial).memory (source+1)=(p.coeff 0).im := by
      simpa [readComplex] using congrArg Complex.im hCoeff
    refine ⟨17,final,?_,program_halted final rfl,le_rfl,rfl,
      ?_,?_,?_,?_,hLength,hFactor,?_,?_,?_,?_⟩
    · rw [show 17=7+10 from rfl,execute_add,hPrefix,Option.bind_some]
      exact hTail
    · simpa [final,linearResult] using hReadyCount
    · simpa [final,linearResult] using hReadyOutput
    · simpa [final,linearResult] using hReadyFront
    · intro j hj
      have hj0 : j=0 := by simp [outputRoots,h1] at hj;omega
      subst j
      simp [final,linearResult,storePair,outputRoots,h1,hReadySource,hReadyArena,hCoeff,hRe,hIm,
        show arena≠arena+1 by omega]
    · intro x hx
      have hReal : x≠(ready initial).indices 17 := by rw [hReadyArena];rcases hx with hx|hx <;> omega
      have hImag : x≠(ready initial).indices 17+1 := by rw [hReadyArena];rcases hx with hx|hx <;> omega
      change storePair (ready initial).memory _ _ _ x=initial.memory x
      rw [storePair_outside _ _ _ _ x hReal hImag]
      exact congrFun hMemory x
    · simpa [final,linearResult] using ready_stack_frame initial
    · intro j hj
      change Function.update (ready initial).indices 3204 _ j=initial.indices j
      rw [Function.update_of_ne (by omega : j≠3204)]
      exact ready_index_frame initial j hj
    · intro j hj
      exact (linear_register_frame (ready initial) j hj).trans (congrFun hReals j)

theorem baseProgram_in_caller (before after : Program) (stop : Instruction)
    (m source arena : ℕ) (hm : m ≤ 1) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (initial : MachineState) (hpc : initial.pc=before.length) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hWords : ∀ j < m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ ticks final,execute (embedProgram before baseProgram after stop) ticks initial=some final ∧
      (embedProgram before baseProgram after stop)[final.pc]?=some stop ∧
      ticks ≤ 17 ∧ final.pc=before.length+17 ∧ final.indices 18=m ∧ final.indices 19=arena ∧
      final.indices 20=arena+2*m ∧ ReadsComplex final.memory arena (outputRoots m p) ∧
      (outputRoots m p).length=m ∧ p=((outputRoots m p).map (fun z => X-C z)).prod ∧
      (∀ x,x < arena ∨ arena+2*m ≤ x → final.memory x=initial.memory x) ∧
      final.indices 5=initial.indices 5 ∧
      (∀ j,3205 ≤ j → final.indices j=initial.indices j) ∧
      (∀ j,3 ≤ j → final.registers j=initial.registers j) := by
  obtain ⟨ticks,result,hRun,hHalt,hClock,hResultPc,hRest⟩:=
    baseProgram_correct m source arena hm p hMonic hDegree {initial with pc:=0} rfl hM hSource hArena hWords
  have hStart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hCall:=embedProgram_execute before baseProgram after stop ticks {initial with pc:=0} result hRun
  rw [hStart] at hCall
  exact ⟨ticks,relocateState before.length result,hCall,
    embedProgram_halt_target before baseProgram after stop result hHalt,hClock,
    congrArg (before.length+·) hResultPc,hRest⟩

end NLARootBaseEndpoint
end
