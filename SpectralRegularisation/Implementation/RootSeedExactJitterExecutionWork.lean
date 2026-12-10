module

public import SpectralRegularisation.Implementation.RootSeedExactJitterProgramWork

@[expose] public section

/-! Full charged execution of the fixed exact jitter program. The tiny
positive real is computed from natural registers91000 and91010. Every
memory word is preserved; the dimension is restored from its saved cache. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedExactJitter
open DeterministicSpectralRegularisation NLANaturalIndexCode

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 91000
  exponent_value : final.indices 93103=exponent initial
  step : final.registers 190=(1/2:ℝ)^exponent initial
  positive : 0 < final.registers 190
  memory : final.memory=initial.memory
  index_frame : ∀ i,5 ≤ i → i ∉ [93100,93101,93102,93103,93190,93191,93192] →
    final.indices i=initial.indices i
  real_frame : ∀ i,6 ≤ i → i ≠ 190 → final.registers i=initial.registers i

theorem Result.pc_transfer {initial final : MachineState} (h : Result initial final)
    (inputPC outputPC : ℕ) : Result {initial with pc:=inputPC} {final with pc:=outputPC} := by
  exact ⟨h.dimension,h.exponent_value,h.step,h.positive,h.memory,h.index_frame,h.real_frame⟩

theorem jitterProgram_correct (initial : MachineState) (hpc : initial.pc=0) :
    ∃ ticks final,execute jitterProgram ticks initial=some final ∧ Halted jitterProgram final ∧
      final.pc=32 ∧ ticks ≤ 13*Nat.clog 2 (exponent initial+1)+21 ∧ Result initial final := by
  let a := run parameters initial
  let ready := realReady a
  have ha : execute jitterProgram 7 initial=some a := parameters_execute initial hpc
  have hpa : a.pc=7 := by
    simpa only [a,parameters,List.length_cons,List.length_nil,hpc,Nat.zero_add] using
      run_pc parameters initial
  have hb : execute jitterProgram 2 a=some ready := real_setup_execute a hpa
  have hready : execute jitterProgram 9 initial=some ready :=
    NLAScalarTrialSelector.execute_trans jitterProgram 7 2 initial a ready ha hb
  obtain ⟨t,out,hpower,hstop,hp,ht,hvalue,hcount,hzero,hr0,hr1,hmem,hi,hr⟩ :=
    NLAScalarIntegerPower.powerProgram_in_caller inputPrefix after (.copy 190 4 31)
      (exponent initial) ready rfl (by
        change (realReady a).registers 0=(exponent initial:ℝ)
        simp only [realReady,Function.update_of_ne (by decide : 0 ≠ 5),Function.update_self]
        exact_mod_cast (parameters_values initial).1)
  change execute jitterProgram t ready=some out at hpower
  have hpcout : out.pc=30 := by simpa only [inputPrefix_length] using hp
  have hlast : execute jitterProgram 2 out=some (returned out) := returned_execute out hpcout
  have htail : execute jitterProgram (t+2) ready=some (returned out) :=
    NLAScalarTrialSelector.execute_trans jitterProgram t 2 ready out (returned out) hpower hlast
  have hcache : out.indices 91000=initial.indices 91000 :=
    (hi 91000 (by decide)).trans (parameters_values initial).2.2.1
  have hzerocache : out.indices 93190=0 :=
    (hi 93190 (by decide)).trans (parameters_values initial).2.1
  have hstep : out.registers 4=(1/2:ℝ)^exponent initial := by
    simpa only [ready,realReady,Function.update_self] using hvalue
  refine ⟨9+(t+2),returned out,
    NLAScalarTrialSelector.execute_trans jitterProgram 9 (t+2) initial ready (returned out) hready htail,
    returned_halted out,rfl,by omega,?_⟩
  constructor
  · simp only [returned,Function.update_self,hcache,hzerocache,Nat.add_zero]
  · change out.indices 93103=exponent initial
    exact (hi 93103 (by decide)).trans (parameters_values initial).1
  · simpa only [returned,Function.update_self] using hstep
  · change 0 < out.registers 4
    rw [hstep]
    positivity
  · exact hmem.trans (run_memory parameters initial)
  · intro i hi5 hout
    have hnot : i ≠ 0 := by omega
    change (Function.update out.indices 0 (out.indices 91000+out.indices 93190)) i=initial.indices i
    rw [Function.update_of_ne hnot]
    exact (hi i hi5).trans (parameters_frame initial i hout)
  · intro i hi6 hnot190
    change (Function.update out.registers 190 (out.registers 4)) i=initial.registers i
    rw [Function.update_of_ne hnot190]
    refine (hr i (by omega)).trans ?_
    change (realReady a).registers i=initial.registers i
    simp only [realReady,Function.update_of_ne (by omega : i ≠ 5),
      Function.update_of_ne (by omega : i ≠ 0)]
    exact congrFun (run_reals parameters initial) i

theorem jitterProgram_in_caller (before afterProgram : Program) (stop : Instruction)
    (initial : MachineState) (hpc : initial.pc=before.length) :
    ∃ ticks final,execute (embedProgram before jitterProgram afterProgram stop) ticks initial=some final ∧
      (embedProgram before jitterProgram afterProgram stop)[final.pc]?=some stop ∧
      final.pc=before.length+32 ∧ ticks ≤ 13*Nat.clog 2 (exponent initial+1)+21 ∧ Result initial final := by
  let source : MachineState := {initial with pc:=0}
  obtain ⟨ticks,out,he,hh,hp,ht,hresult⟩ := jitterProgram_correct source rfl
  have hs : relocateState before.length source=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  refine ⟨ticks,relocateState before.length out,?_,
    embedProgram_halt_target before jitterProgram afterProgram stop out hh,?_,ht,?_⟩
  · have h := embedProgram_execute before jitterProgram afterProgram stop ticks source out he
    rw [hs] at h
    exact h
  · change before.length+out.pc=before.length+32
    rw [hp]
  · have h := hresult.pc_transfer initial.pc (before.length+out.pc)
    have hinitial : {source with pc:=initial.pc}=initial := by cases initial; rfl
    rw [hinitial] at h
    exact h

end NLARootSeedExactJitter
end
