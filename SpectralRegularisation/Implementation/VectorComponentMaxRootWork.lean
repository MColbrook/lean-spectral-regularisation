module

public import SpectralRegularisation.Implementation.VectorComponentMaxInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorComponentMaxRoot
open DeterministicSpectralRegularisation NLAVectorComponentMax NLAVectorComponentMaxProgram
open NLAVectorComponentMaxEffects NLAVectorComponentMaxInvariant NLAVectorSquaredSumProgram

theorem loop_remaining (remaining j count source stride : ℕ) (initial state : MachineState)
    (hsum : remaining+j=count) (h : Invariant count source stride j initial state) :
    ∃ticks final,execute maxProgram ticks state=some final ∧ Halted maxProgram final ∧
      final.pc=25 ∧ ticks ≤ 14*remaining+4 ∧ Result count source stride initial final := by
  induction remaining generalizing j state with
  | zero =>
    have hj : j=count := by omega
    subst j
    obtain ⟨ticks,he,ht⟩:=ending_execution state h.pc
      (by rw [h.countWord,h.counter]) h.zero
    exact ⟨ticks,NLAVectorComponentMaxProgram.endingState state,he,NLAVectorComponentMaxProgram.ending_halted state,rfl,by omega,
      ending_result count source stride initial state h⟩
  | succ rem ih =>
    have hguard : state.indices 59500<state.indices 59000 := by
      rw [h.counter,h.countWord]
      omega
    obtain ⟨tb,hb,htb⟩:=round_execution state h.pc hguard h.one
    obtain ⟨tr,final,he,hh,hpc,ht,hr⟩:=ih (j+1) (roundState state) (by omega)
      (round_invariant count source stride j initial state h)
    have hex:=NLAScalarTrialSelector.execute_trans maxProgram tb tr state (roundState state) final hb he
    exact ⟨tb+tr,final,hex,hh,hpc,by omega,hr⟩

theorem maxProgram_correct (count source stride : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hc : initial.indices 59000=count)
    (hs : initial.indices 59001=source) (hstride : initial.indices 59002=stride) :
    ∃ticks final,execute maxProgram ticks initial=some final ∧ Halted maxProgram final ∧
      final.pc=25 ∧ ticks ≤ 14*count+12 ∧ Result count source stride initial final := by
  have hInit:=setup_invariant count source stride initial hc hs hstride
  obtain ⟨ticks,final,he,hh,hpc,ht,hr⟩:=loop_remaining count 0 count source stride
    initial (setupState initial) (by omega) hInit
  have hex:=NLAScalarTrialSelector.execute_trans maxProgram 8 ticks initial (setupState initial)
    final (setup_execution initial hp) he
  exact ⟨8+ticks,final,hex,hh,hpc,by omega,hr⟩

theorem actual_dimension_calibration (count source stride : ℕ) (initial final : MachineState)
    (h : Result count source stride initial final)
    (hpositive : 0 < value count stride source initial.memory) :
    0 < final.registers 70 ∧
      1 ≤ value count stride source (fun i=>initial.memory i/final.registers 70) ∧
      value count stride source (fun i=>initial.memory i/final.registers 70) ≤ 2*(count:ℝ) := by
  rw [h.maximumWord]
  exact ⟨positive_maximum count stride source initial.memory hpositive,
    dimension_calibration count stride source initial.memory hpositive⟩

theorem maxProgram_in_caller (before after : Program) (stop : Instruction)
    (count source stride : ℕ) (state : MachineState) (hp : state.pc=before.length)
    (hc : state.indices 59000=count) (hs : state.indices 59001=source)
    (hstride : state.indices 59002=stride) :
    ∃ticks final,execute (embedProgram before maxProgram after stop) ticks state=some final ∧
      (embedProgram before maxProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+25 ∧ ticks ≤ 14*count+12 ∧ Result count source stride state final := by
  let initial : MachineState:={state with pc:=0}
  obtain ⟨ticks,result,he,hh,hpc,ht,h⟩:=maxProgram_correct count source stride initial rfl hc hs hstride
  have hStart : relocateState before.length initial=state := by
    change {state with pc:=before.length+0}=state
    rw [Nat.add_zero,←hp]
  have hemb:=embedProgram_execute before maxProgram after stop ticks initial result he
  rw [hStart] at hemb
  exact ⟨ticks,relocateState before.length result,hemb,
    embedProgram_halt_target before maxProgram after stop result hh,
    congrArg (before.length+·) hpc,ht,h.maximumWord,h.square,h.countWord,h.counter,h.memory,h.indices,h.reals⟩

end NLAVectorComponentMaxRoot
