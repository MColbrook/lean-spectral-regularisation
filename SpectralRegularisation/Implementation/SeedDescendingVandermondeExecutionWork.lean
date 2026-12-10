module

public import SpectralRegularisation.Implementation.SeedDescendingVandermondeLoopWork
public import SpectralRegularisation.Implementation.SeedDescendingVandermondeFramesWork

@[expose] public section

/-! Complete fixed-program descending Vandermonde construction from ordinary
node memory. Every complex power is computed; no power table is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedDescendingVandermonde
open DeterministicSpectralRegularisation NLASeedDescendingVandermondeProgram
  NLASeedDescendingVandermondeState NLASeedDescendingVandermondeMemory
  NLASeedDescendingVandermondeLoop NLASeedDescendingVandermondeFrames NLAComplexSelectionMemory

structure Result (initial final : MachineState) : Prop where
  words : ∀ i < initial.indices 98000,∀ j < initial.indices 98000,
    word final.memory (initial.indices 98002) (i*initial.indices 98000+j)=
      word initial.memory (initial.indices 98001) j^(initial.indices 98000-1-i)
  memory_frame : ∀ x,x < initial.indices 98002 ∨
    initial.indices 98002+2*(initial.indices 98000*initial.indices 98000) ≤ x →
    final.memory x=initial.memory x
  index_frame : IndexFrame initial final
  real_frame : ∀ i,12 ≤ i → final.registers i=initial.registers i

theorem clock_cubic_bound (n : ℕ) :
    ((22*n+29)*n+8)*n+6 ≤ 65*(n+1)^3 := by
  ring_nf
  omega

theorem vandermondeProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hspan : initial.indices 98001+2*initial.indices 98000 ≤ initial.indices 98002) :
    ∃ ticks final,execute vandermondeProgram ticks initial=some final ∧
      Halted vandermondeProgram final ∧ final.pc=61 ∧
      ticks ≤ 65*(initial.indices 98000+1)^3 ∧ Result initial final := by
  let ready : MachineState:=callResult 0 1 (setupState initial)
  have hsetupRaw:=setup_execution {initial with pc:=0} rfl
  have heSetup : execute vandermondeProgram 5 initial=some ready :=
    execute_call 0 1 setup (by decide) rfl initial (setupState initial) hp 4 hsetupRaw.1 hsetupRaw.2
  have hInv : OuterInvariant (initial.indices 98000) (initial.indices 98001) (initial.indices 98002)
      0 initial ready := by
    refine ⟨(setup_parameters initial).call_transfer 0 1,rfl,?_,?_,?_⟩
    · change (setupState initial).indices 98100=0
      simp [setupState]
    · intro t ht
      omega
    · intro x hx
      rfl
  obtain ⟨ticks,final,heLoop,hh,hpc,hFinal,hclock⟩:=
    outer_loop (initial.indices 98000) (initial.indices 98001) (initial.indices 98002) initial hspan
      (initial.indices 98000) 0 ready (by omega) hInv
  have heAll:=NLAScalarTrialSelector.execute_trans vandermondeProgram 5 ticks initial ready final heSetup heLoop
  have hFrames:=execution_frames (5+ticks) initial final heAll
  refine ⟨5+ticks,final,heAll,hh,hpc,?_,⟨?_,hFinal.memory,hFrames.1,hFrames.2⟩⟩
  · have hc:=clock_cubic_bound (initial.indices 98000)
    omega
  · intro i hi j hj
    have hw:=hFinal.words (i*initial.indices 98000+j) (flatten_lt _ _ _ hi hj)
    rw [expectedWord_flatten _ _ _ i j hj] at hw
    exact hw

theorem Result.pc_transfer {initial final : MachineState} (h : Result initial final)
    (inputPC outputPC : ℕ) : Result {initial with pc:=inputPC} {final with pc:=outputPC} :=
  ⟨h.words,h.memory_frame,h.index_frame,h.real_frame⟩

theorem vandermondeProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hp : initial.pc=before.length)
    (hspan : initial.indices 98001+2*initial.indices 98000 ≤ initial.indices 98002) :
    ∃ ticks final,execute (embedProgram before vandermondeProgram after stop) ticks initial=some final ∧
      (embedProgram before vandermondeProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+61 ∧ ticks ≤ 65*(initial.indices 98000+1)^3 ∧ Result initial final := by
  obtain ⟨ticks,result,he,hh,hpc,hclock,hfinal⟩:=vandermondeProgram_correct {initial with pc:=0} rfl hspan
  have hstart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  have hembed:=embedProgram_execute before vandermondeProgram after stop ticks {initial with pc:=0} result he
  rw [hstart] at hembed
  exact ⟨ticks,relocateState before.length result,hembed,embedProgram_halt_target before _ after stop result hh,
    congrArg (before.length+·) hpc,hclock,⟨hfinal.words,hfinal.memory_frame,hfinal.index_frame,hfinal.real_frame⟩⟩

end NLASeedDescendingVandermonde
end
