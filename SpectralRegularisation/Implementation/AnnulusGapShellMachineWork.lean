module

/- Actual conditional return after the counted-circle program. A found gap
   keeps its computed circle. Exhaustion executes five index/read operations
   to fetch the shell endpoints L[g-1] and U[h]. All controls are charged. -/
public import SpectralRegularisation.Implementation.AnnulusGapCircleProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusGapShellMachine
open DeterministicSpectralRegularisation NLAAnnulusGapCircleProgram

def suffix : Program := [
  .indexBranchLT 3 6 21 26,.indexSub 9 1 6 22,.indexAdd 10 15 9 23,
  .read 0 10 24,.indexAdd 11 16 2 25,.read 1 11 26,.halt]

def gapShellProgram : Program :=
  embedProgram [] circleProgram suffix (.indexLiteral 6 1 20)

def circleReturn (s : MachineState) : MachineState :=
  {s with
    pc:=26
    indices:=Function.update s.indices 6 1}

def shellReturn (g h left right : ℕ) (s : MachineState) : MachineState :=
  let f := Function.update s.indices 6 1
  let f := Function.update f 9 (g-1)
  let f := Function.update f 10 (left+(g-1))
  let f := Function.update f 11 (right+h)
  {s with
    pc:=26
    indices:=f
    registers:=Function.update (Function.update s.registers 0 (s.memory (left+(g-1))))
      1 (s.memory (right+h))}

theorem gapShellProgram_size : gapShellProgram.length=27 := by
  simp [gapShellProgram,embedProgram,suffix,circleProgram_size]

theorem program_halted (s : MachineState) (hpc : s.pc=26) : Halted gapShellProgram s := by
  change gapShellProgram[s.pc]?=some .halt
  rw [hpc]
  rfl

theorem circle_return_execute (s : MachineState) (hpc : s.pc=19) (hFlag : s.indices 3=1) :
    execute gapShellProgram 2 s=some (circleReturn s) := by
  simp [execute,step,gapShellProgram,embedProgram,suffix,circleProgram,
    NLAAnnulusGapScanMachine.gapProgram,NLAAnnulusMidpointMachine.midpointProgram,
    relocateInstruction,hpc,hFlag,circleReturn]

theorem shell_return_execute (g h left right : ℕ) (s : MachineState) (hpc : s.pc=19)
    (hFlag : s.indices 3=0) (hG : s.indices 1=g) (hH : s.indices 2=h)
    (hLeft : s.indices 15=left) (hRight : s.indices 16=right) :
    execute gapShellProgram 7 s=some (shellReturn g h left right s) := by
  simp [execute,step,gapShellProgram,embedProgram,suffix,circleProgram,
    NLAAnnulusGapScanMachine.gapProgram,NLAAnnulusMidpointMachine.midpointProgram,
    relocateInstruction,hpc,hFlag,hG,hH,hLeft,hRight,shellReturn]

theorem circle_return_frames (s : MachineState) :
    (circleReturn s).memory=s.memory ∧ (circleReturn s).registers=s.registers ∧
      (∀ i, i ≤ 2 ∨ 20 ≤ i → (circleReturn s).indices i=s.indices i) ∧
      (circleReturn s).indices 3=s.indices 3 ∧ (circleReturn s).indices 4=s.indices 4 := by
  refine ⟨rfl,rfl,?_,by simp [circleReturn],by simp [circleReturn]⟩
  intro i hi
  simp only [circleReturn,Function.update_of_ne (show i≠6 by omega)]

theorem shell_return_frames (g h left right : ℕ) (s : MachineState) :
    (shellReturn g h left right s).memory=s.memory ∧
      (∀ i, 2 ≤ i → (shellReturn g h left right s).registers i=s.registers i) ∧
      (∀ i, i ≤ 2 ∨ 20 ≤ i → (shellReturn g h left right s).indices i=s.indices i) ∧
      (shellReturn g h left right s).indices 3=s.indices 3 ∧
      (shellReturn g h left right s).indices 4=s.indices 4 := by
  refine ⟨rfl,?_,?_,by simp [shellReturn],by simp [shellReturn]⟩
  · intro i hi
    simp [shellReturn,Function.update_of_ne (show i≠0 by omega),Function.update_of_ne (show i≠1 by omega)]
  · intro i hi
    simp [shellReturn,Function.update_of_ne (show i≠6 by omega),Function.update_of_ne (show i≠9 by omega),
      Function.update_of_ne (show i≠10 by omega),Function.update_of_ne (show i≠11 by omega)]

theorem shell_return_values (g h left right : ℕ) (s : MachineState) :
    (shellReturn g h left right s).registers 0=s.memory (left+(g-1)) ∧
      (shellReturn g h left right s).registers 1=s.memory (right+h) := by
  simp [shellReturn]

theorem execute_circle_prefix (initial final : MachineState) (ticks : ℕ)
    (hRun : execute circleProgram ticks initial=some final) :
    execute gapShellProgram ticks initial=some final := by
  have h := embedProgram_execute [] circleProgram suffix (.indexLiteral 6 1 20) ticks initial final hRun
  simpa only [gapShellProgram,List.length_nil,
    show ∀ s : MachineState,relocateState 0 s=s by intro s;simp [relocateState]] using h

end NLAAnnulusGapShellMachine
end
