module

public import SpectralRegularisation.Implementation.NormBisectionFramesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLANormBisectionRoot
open DeterministicSpectralRegularisation NLANormBisectionAlgebra NLANormBisectionProgram
open NLANormBisectionExecution NLANormBisectionFrames

structure Result (initial final : MachineState) : Prop where
  estimate_positive : 0 < final.registers 1
  square : final.registers 2=(final.registers 1)^2
  squared_bounds : initial.registers 0 ≤ final.registers 2 ∧ final.registers 2 ≤ (81/64:ℝ)*initial.registers 0
  estimate_bounds : Real.sqrt (initial.registers 0) ≤ final.registers 1 ∧ final.registers 1 ≤ (9/8:ℝ)*Real.sqrt (initial.registers 0)
  input_preserved : final.registers 0=initial.registers 0
  indices_preserved : final.indices=initial.indices
  memory_preserved : final.memory=initial.memory
  real_frame : ∀i,8 ≤ i → final.registers i=initial.registers i

theorem bisectionProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hx : 0 < initial.registers 0) (hd : 0 < initial.registers 1)
    (hl : initial.registers 0 ≤ (initial.registers 1)^2)
    (hu : (initial.registers 1)^2 ≤ 4*initial.registers 0) :
    ∃final,execute bisectionProgram 18 initial=some final ∧ Halted bisectionProgram final ∧
      final.pc=21 ∧ Result initial final := by
  have ht:=Real.sqrt_pos.mpr hx
  have hs:=Real.sq_sqrt hx.le
  have bounds:=threeSteps_bounds _ _ _ ht hd hs hl hu
  have squared:=threeSteps_squared _ _ _ ht hd hs hl hu
  have hpair:=program_pair initial
  have he : (programState initial).registers 1=(threeSteps (initial.registers 0) (initial.registers 1)).2 := congrArg Prod.snd hpair
  refine ⟨programState initial,program_execution initial hp,program_halted initial,program_pc initial,?_,program_square initial,?_,?_,program_input initial,program_indices initial,program_memory initial,program_high initial⟩
  · exact he.symm ▸ bounds.1
  · simpa only [program_square,he] using squared
  · simpa only [he] using bounds.2

theorem bisectionProgram_in_caller (before after : Program) (stop : Instruction)
    (state : MachineState) (hp : state.pc=before.length)
    (hx : 0 < state.registers 0) (hd : 0 < state.registers 1)
    (hl : state.registers 0 ≤ (state.registers 1)^2) (hu : (state.registers 1)^2 ≤ 4*state.registers 0) :
    ∃final,execute (embedProgram before bisectionProgram after stop) 18 state=some final ∧
      (embedProgram before bisectionProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+21 ∧ Result state final := by
  let start : MachineState:={state with pc:=0}
  obtain ⟨result,he,hh,hpc,h⟩:=bisectionProgram_correct start rfl hx hd hl hu
  have hStart : relocateState before.length start=state := by
    change {state with pc:=before.length+0}=state
    rw [Nat.add_zero,←hp]
  have hemb:=embedProgram_execute before bisectionProgram after stop 18 start result he
  rw [hStart] at hemb
  exact ⟨relocateState before.length result,hemb,embedProgram_halt_target before bisectionProgram after stop result hh,
    congrArg (before.length+·) hpc,h.estimate_positive,h.square,h.squared_bounds,h.estimate_bounds,
    h.input_preserved,h.indices_preserved,h.memory_preserved,h.real_frame⟩

end NLANormBisectionRoot
