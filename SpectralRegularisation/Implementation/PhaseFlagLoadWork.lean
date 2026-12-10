module

public import SpectralRegularisation.Implementation.PhaseFlagWriteWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseFlagLoad
open DeterministicSpectralRegularisation

/-- Source rows contain a.re,a.im,b.re,b.im; no preloaded node is assumed. -/
def loadProgram : Program := [
  .indexLiteral 37025 4 1,.indexMul 37024 37022 37025 2,
  .indexAdd 37024 37020 37024 3,.read 27 37024 4,
  .indexLiteral 37025 1 5,.indexAdd 37024 37024 37025 6,.read 28 37024 7,
  .indexAdd 37024 37024 37025 8,.read 29 37024 9,
  .indexAdd 37024 37024 37025 10,.read 30 37024 11,.halt]

def loadState (s : MachineState) : MachineState :=
  let base:=s.indices 37020+4*s.indices 37022
  let r0:=Function.update s.registers 27 (s.memory base)
  let r1:=Function.update r0 28 (s.memory (base+1))
  let r2:=Function.update r1 29 (s.memory (base+2))
  {s with pc:=11,indices:=Function.update (Function.update s.indices 37025 1) 37024 (base+3),registers:=Function.update r2 30 (s.memory (base+3))}

theorem loadProgram_length : loadProgram.length=12 := by decide

theorem load_execute (s : MachineState) (hpc : s.pc=0) :
    execute loadProgram 11 s=some (loadState s) := by
  simp [execute,step,loadProgram,hpc,loadState,Nat.mul_comm,Nat.add_assoc]
  funext i
  by_cases h24 : i=37024 <;> by_cases h25 : i=37025 <;> simp_all

theorem loadState_words (s : MachineState) :
    (loadState s).registers 27=s.memory (s.indices 37020+4*s.indices 37022) ∧
    (loadState s).registers 28=s.memory (s.indices 37020+4*s.indices 37022+1) ∧
    (loadState s).registers 29=s.memory (s.indices 37020+4*s.indices 37022+2) ∧
    (loadState s).registers 30=s.memory (s.indices 37020+4*s.indices 37022+3) ∧
    (loadState s).memory=s.memory ∧
    (∀ i : ℕ, i≠37024 → i≠37025 → (loadState s).indices i=s.indices i) ∧
    (∀ r : ℕ, r≠27 → r≠28 → r≠29 → r≠30 → (loadState s).registers r=s.registers r) := by
  simp [loadState,Function.update_of_ne]
  constructor
  · intro i h24 h25
    simp [Function.update_of_ne h24,Function.update_of_ne h25]
  · intro r h27 h28 h29 h30
    simp [Function.update_of_ne h27,Function.update_of_ne h28,Function.update_of_ne h29,Function.update_of_ne h30]

end NLAPhaseFlagLoad
