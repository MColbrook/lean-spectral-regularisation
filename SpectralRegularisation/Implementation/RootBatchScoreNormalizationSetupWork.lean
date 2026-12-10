module

public import SpectralRegularisation.Implementation.RootBatchScoreNormalizationPointWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Bind the fresh query, normalized alpha and beta for the all-point
selector, and compute its literal 4M threshold from the preserved radius. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Normalize
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setup : List Assignment := [
  .literal 130708 0,.literal 130710 0,.literal 130711 1,.literal 130712 2,
  .mul 130729 0 130712,.add 130730 31 130729,
  .add 114001 113707 130708,.add 114002 31 130708,.add 114003 16 130708]

def init (s : MachineState) : MachineState:=run setup s

structure Setup (a b : MachineState) : Prop where
  zero : b.indices 130708=0
  counter : b.indices 130710=0
  one : b.indices 130711=1
  two : b.indices 130712=2
  finish : b.indices 130730=a.indices 31+2*a.indices 0
  query : b.indices 114001=a.indices 113707
  alphaTable : b.indices 114002=a.indices 31
  betaTable : b.indices 114003=a.indices 16
  memory : b.memory=a.memory
  reals : b.registers=a.registers
  indices : ∀ i,(i<114001 ∨ 114004 ≤ i)→(i<130708 ∨ 130731 ≤ i)→ b.indices i=a.indices i

theorem setup_correct (a : MachineState) (pc : a.pc=0) :
    execute (program setup) 9 a=some (init a) ∧ Halted (program setup) (init a) ∧ Setup a (init a) := by
  obtain ⟨e,h,_⟩:=NLANaturalIndexCode.program_correct setup a pc
  refine ⟨e,h,?_,?_,?_,?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals try (solve | simp [init,setup,run,applyAssignment,value,destination,Nat.mul_comm])
  intro i h1 h2
  apply run_index_outside
  intro x hx
  simp only [setup,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h|h <;> subst x <;> simp only [destination] <;> omega

def finishCode : Program := [
  .indexAdd 31 130730 130708 1,.literal 7 4194304 2,.indexToReal 8 0 3,
  .mul 7 7 8 4,.div 114001 7 106180 5,.halt]

def finishState (s : MachineState) : MachineState :=
  {s with
    pc:=5
    indices:=Function.update s.indices 31 (s.indices 130730+s.indices 130708)
    registers:=Function.update (Function.update (Function.update (Function.update s.registers 7 4194304)
      8 (s.indices 0:ℝ)) 7 (4194304*(s.indices 0:ℝ))) 114001 (4194304*(s.indices 0:ℝ)/s.registers 106180)}

theorem finish_correct (s : MachineState) (pc : s.pc=0) (rad : s.registers 106180≠0) :
    execute finishCode 5 s=some (finishState s) ∧ Halted finishCode (finishState s) := by
  constructor
  · simp [execute,step,finishCode,finishState,pc,rad]
  · rfl

end NLARootBatch.Normalize
end
