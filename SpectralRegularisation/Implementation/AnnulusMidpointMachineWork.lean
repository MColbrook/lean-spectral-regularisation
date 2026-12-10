module

/- Executed midpoint of the two annulus boundary words. Three field steps;
   ordinary real inputs0/1, output2, scratch3. No division or root oracle. -/
public import SpectralRegularisation.Implementation.AnnulusQueryNumericsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusMidpointMachine
open DeterministicSpectralRegularisation

def midpointProgram : Program := [
  .add 2 0 1 1,.literal 3 (1/2) 2,.mul 2 2 3 3,.halt]

def midpointState (s : MachineState) : MachineState :=
  let f := Function.update s.registers 2 (s.registers 0+s.registers 1)
  let f := Function.update f 3 (1/2)
  {s with pc:=3,registers:=Function.update f 2 ((s.registers 0+s.registers 1)*(1/2))}

theorem midpointProgram_length : midpointProgram.length=4 := by decide

theorem midpointProgram_execute (s : MachineState) (hpc : s.pc=0) :
    execute midpointProgram 3 s=some (midpointState s) := by
  simp [execute,step,midpointProgram,midpointState,hpc]

theorem midpointState_frames (s : MachineState) :
    (midpointState s).memory=s.memory ∧ (midpointState s).indices=s.indices ∧
      (∀ i,i≠2 → i≠3 → (midpointState s).registers i=s.registers i) := by
  refine ⟨rfl,rfl,?_⟩
  intro i h2 h3
  simp [midpointState,Function.update_of_ne,h2,h3]

theorem midpointState_value (s : MachineState) :
    (midpointState s).registers 2=(s.registers 0+s.registers 1)/2 := by
  simp [midpointState,div_eq_mul_inv]

theorem midpointProgram_correct (s : MachineState) (hpc : s.pc=0) :
    ∃ final,execute midpointProgram 3 s=some final ∧ Halted midpointProgram final ∧
      final.pc=3 ∧ final.registers 2=(s.registers 0+s.registers 1)/2 ∧
      final.memory=s.memory ∧ final.indices=s.indices ∧
      (∀ i,i≠2 → i≠3 → final.registers i=s.registers i) := by
  exact ⟨midpointState s,midpointProgram_execute s hpc,rfl,rfl,
    midpointState_value s,(midpointState_frames s).1,(midpointState_frames s).2⟩

theorem midpointProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc=before.length) :
    ∃ final,execute (embedProgram before midpointProgram after stop) 3 s=some final ∧
      (embedProgram before midpointProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+3 ∧ final.registers 2=(s.registers 0+s.registers 1)/2 ∧
      final.memory=s.memory ∧ final.indices=s.indices ∧
      (∀ i,i≠2 → i≠3 → final.registers i=s.registers i) := by
  obtain ⟨result,he,hh,hp,hR,hm,hi,hFrame⟩ := midpointProgram_correct {s with pc:=0} rfl
  have hStart : relocateState before.length {s with pc:=0}=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before midpointProgram after stop 3 {s with pc:=0} result he
  rw [hStart] at hCall
  exact ⟨relocateState before.length result,hCall,
    embedProgram_halt_target before midpointProgram after stop result hh,
    congrArg (before.length+·) hp,hR,hm,hi,hFrame⟩

end NLAAnnulusMidpointMachine
end
