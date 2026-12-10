module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.RootReciprocalSqrtMathWork

@[expose] public section

/-! Existing17-opcode realization of reciprocal-square-root Newton steps.
Nat84000 is an iteration count; a caller must compute its required precision
and count. The program performs no square-root or division instruction. -/
noncomputable section
set_option autoImplicit false
namespace NLARootReciprocalSqrt
open DeterministicSpectralRegularisation

def newtonProgram : Program := [
  .literal 4 3 1, .literal 5 (1/2) 2,
  .indexLiteral 84001 0 3, .indexLiteral 84002 1 4,
  .indexBranchLT 84001 84000 5 12,
  .mul 2 1 1 6, .mul 2 0 2 7, .sub 3 4 2 8,
  .mul 1 1 3 9, .mul 1 1 5 10,
  .indexAdd 84001 84001 84002 11, .copy 0 0 4, .halt]

def newtonReady (s : MachineState) : MachineState :=
  {s with
    pc := 4
    registers := Function.update (Function.update s.registers 4 3) 5 (1/2)
    indices := Function.update (Function.update s.indices 84001 0) 84002 1}

def newtonRound (s : MachineState) : MachineState :=
  {s with
    pc := 4
    registers := Function.update (Function.update
      (Function.update s.registers 2 (s.registers 0*(s.registers 1)^2))
      3 (3-s.registers 0*(s.registers 1)^2))
      1 (reciprocalStep (s.registers 0) (s.registers 1))
    indices := Function.update s.indices 84001 (s.indices 84001+1)}

theorem newtonProgram_length : newtonProgram.length=13 := rfl

theorem newton_setup (s : MachineState) (hp : s.pc=0) :
    execute newtonProgram 4 s=some (newtonReady s) := by
  simp [execute,step,newtonProgram,hp,newtonReady]

theorem newton_body (s : MachineState) (hp : s.pc=4)
    (hguard : s.indices 84001 < s.indices 84000)
    (hone : s.indices 84002=1)
    (hthree : s.registers 4=3) (hhalf : s.registers 5=1/2) :
    execute newtonProgram 8 s=some (newtonRound s) := by
  simp [execute,step,newtonProgram,hp,hguard,hone,hthree,hhalf,
    newtonRound,reciprocalStep,Function.update_apply]
  funext i
  by_cases h0 : i=0
  · simp [h0]
  by_cases h1 : i=1
  · simp [h1]
    ring
  by_cases h2 : i=2
  · simp [h2,pow_two]
  by_cases h3 : i=3
  · simp [h3,pow_two]
  · simp [h0,h1,h2,h3]

theorem newton_exit (s : MachineState) (hp : s.pc=4)
    (hguard : s.indices 84000 ≤ s.indices 84001) :
    execute newtonProgram 1 s=some {s with pc:=12} ∧
      Halted newtonProgram {s with pc:=12} := by
  simp [execute,step,newtonProgram,hp,not_lt.mpr hguard,Halted]

theorem newtonRound_values (s : MachineState) :
    (newtonRound s).registers 1=reciprocalStep (s.registers 0) (s.registers 1) ∧
      (newtonRound s).indices 84001=s.indices 84001+1 := by
  simp [newtonRound]

theorem newtonRound_frame (s : MachineState) :
    (newtonRound s).memory=s.memory ∧
      (∀ i, i≠84001 → (newtonRound s).indices i=s.indices i) ∧
      (newtonRound s).registers 0=s.registers 0 ∧
      (newtonRound s).registers 4=s.registers 4 ∧
      (newtonRound s).registers 5=s.registers 5 ∧
      (∀ i, 6 ≤ i → (newtonRound s).registers i=s.registers i) := by
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · intro i hi
    simp [newtonRound,hi]
  · simp [newtonRound]
  · simp [newtonRound]
  · simp [newtonRound]
  · intro i hi
    simp [newtonRound,show i≠1 by omega,show i≠2 by omega,show i≠3 by omega]

end NLARootReciprocalSqrt
end
