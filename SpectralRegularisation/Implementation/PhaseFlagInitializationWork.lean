module

public import SpectralRegularisation.Implementation.MemoryZeroWork
public import SpectralRegularisation.Implementation.PhaseExclusionFlagsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseFlagInitialization
open DeterministicSpectralRegularisation NLAPhaseExclusionFlags

def setup : Program := [
  .indexLiteral 37025 1 1,.indexAdd 0 37000 37025 2,
  .indexLiteral 37024 0 3,.indexAdd 16 37021 37024 4]
def initProgram : Program := embedProgram setup NLAMemoryZero.zeroProgram [] .halt
def ready (s : MachineState) : MachineState :=
  let i0:=Function.update s.indices 37025 1
  let i1:=Function.update i0 0 (s.indices 37000+1)
  let i2:=Function.update i1 37024 0
  {s with pc:=4,indices:=Function.update i2 16 (s.indices 37021)}

theorem setup_length : setup.length=4 := by decide
theorem initProgram_length : initProgram.length=13 := by simp [initProgram,embedProgram,setup_length,NLAMemoryZero.zeroProgram_length]
theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute initProgram 4 s=some (ready s) := by
  simp [execute,step,initProgram,embedProgram,setup,ready,hp]

theorem initProgram_correct (M base : ℕ) (s : MachineState) (hp : s.pc=0)
    (hM : s.indices 37000=M) (hb : s.indices 37021=base) :
    ∃ ticks f,execute initProgram ticks s=some f ∧ Halted initProgram f ∧
      f.pc=12 ∧ ticks≤4*M+13 ∧ FlagWords M base ∅ f.memory ∧
      (∀ z : ℕ, z<base ∨ base+(M+1)≤z → f.memory z=s.memory z) ∧
      (∀ i : ℕ, 4 ≤ i → i≠16 → i≠37024 → i≠37025 → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 1 ≤ r → f.registers r=s.registers r) := by
  obtain ⟨t,f,he,hh,hpf,ht,hzero,hmem,h0,h3,hidx,hreal⟩:=
    NLAMemoryZero.zeroProgram_in_caller setup [] .halt (M+1) base (ready s)
      (by simp [ready,setup_length]) (by simp [ready,hM]) (by simp [ready,hb])
  change execute initProgram t (ready s)=some f at he
  change initProgram[f.pc]?=some .halt at hh
  refine ⟨4+t,f,?_,hh,?_,by omega,?_,hmem,?_,hreal⟩
  · rw [execute_add,setup_execute s hp,Option.bind_some];exact he
  · simpa [setup_length] using hpf
  · apply zero_words
    intro j hj
    exact hzero j (by omega)
  · intro i hi h16 h24 h25
    rw [hidx i hi]
    simp [ready,Function.update_of_ne h16,Function.update_of_ne h24,Function.update_of_ne h25,Function.update_of_ne (by omega : i≠0)]

end NLAPhaseFlagInitialization
