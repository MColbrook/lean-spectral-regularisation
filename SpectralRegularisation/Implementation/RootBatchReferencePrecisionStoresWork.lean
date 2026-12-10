module

public import SpectralRegularisation.Implementation.RootBatchReferencePrecisionMachineWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
namespace NLARootBatch.ReferencePrecisionMachine
open DeterministicSpectralRegularisation

def threeWords (memory : ℕ → ℝ) (a : ℕ) (key label bits : ℝ) : ℕ → ℝ :=
  Function.update (Function.update (Function.update memory a key) (a+1) label) (a+2) bits

def written (s : MachineState) : MachineState :=
  {s with
    pc := 8
    registers := Function.update s.registers 171005 (s.indices 171000 : ℝ)
    indices := Function.update (Function.update s.indices 171002 (s.indices 171002+3))
      171000 (s.indices 171000+1)
    memory := threeWords s.memory (s.indices 171002) (s.registers 171003)
      (s.indices 171000 : ℝ) (s.registers 171002)}

theorem write_row (s : MachineState) (pc : s.pc=18) (one : s.indices 171001=1) :
    execute program 8 s = some (written s) := by
  simp [execute,step,program,pc,one,written,threeWords,Function.update_apply]
  all_goals funext q
  all_goals by_cases a : q=171002 <;> by_cases b : q=171000 <;>
    simp [Function.update_apply,a,b] <;> omega

def writeI (x : ℕ → ℕ) (i a : ℕ) : ℕ → ℕ := Function.update x i a

def initialized (s : MachineState) : MachineState :=
  let base := 32 * s.indices 91010 + 128
  {s with
    pc := 8
    indices := writeI (writeI (writeI (writeI (writeI s.indices
      171000 0) 171001 1) 171004 base) 171005 128) 171002 (s.indices 31)
    registers := Function.update s.registers 171000 (base : ℝ)}

theorem setup (s : MachineState) (pc : s.pc=0) :
    execute program 8 s = some (initialized s) := by
  simp [execute,step,program,pc,initialized,writeI,Function.update_apply]
  all_goals funext q
  all_goals by_cases a : q=171002 <;> by_cases b : q=171004 <;>
    by_cases c : q=171005 <;> simp [Function.update_apply,a,b,c]

def finished (s : MachineState) : MachineState :=
  {s with
    pc := 33
    indices := writeI (writeI (writeI (writeI (writeI s.indices
      114310 (s.indices 0)) 114311 (s.indices 31)) 114312 (s.indices 171002))
      171004 (3*s.indices 0)) 31 (s.indices 171002 + 3*s.indices 0)}

theorem finish (s : MachineState) (pc : s.pc=8) (done : s.indices 0 ≤ s.indices 171000) :
    execute program 8 s=some (finished s) ∧ Halted program (finished s) := by
  constructor
  · simp [execute,step,program,pc,not_lt.mpr done,finished,writeI,Function.update_apply]
    all_goals funext q
    all_goals by_cases a : q=31 <;> by_cases b : q=171004 <;> by_cases c : q=114310 <;>
      by_cases e : q=114311 <;> by_cases f : q=114312 <;> simp [Function.update_apply,a,b,c,e,f]
  · rfl

end NLARootBatch.ReferencePrecisionMachine
end
