module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPowerMathWork

@[expose] public section

/-! Literal squaring-table code and exact loop state. The zero-depth
case allocates no table word. Each entered level takes exactly five ticks. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorPowerState
open DeterministicSpectralRegularisation NLAIndividualReferenceSelectorPowerMath

def powerProgram : Program := [
  .indexLiteral 114181 0 1,.indexLiteral 114161 1 2,.indexLiteral 114185 0 3,
  .indexAdd 114180 114012 0 4,.indexAdd 114182 114180 114185 5,.literal 21 4 6,
  .branchLT 14 21 11 7,.write 114182 21 8,.mul 21 21 21 9,
  .indexAdd 114181 114181 114161 10,.indexAdd 114182 114182 114161 6,
  .indexAdd 31 114182 114185 12,.halt]

def tableBase (initial : MachineState) : ℕ := initial.indices 114012+initial.indices 0

def initialized (s : MachineState) : MachineState :=
  {s with
    pc:=6
    indices:=Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 114181 0) 114161 1) 114185 0)
      114180 (tableBase s)) 114182 (tableBase s)
    registers:=Function.update s.registers 21 4}

def nextState (s : MachineState) : MachineState :=
  {s with
    pc:=6
    indices:=Function.update (Function.update s.indices 114181 (s.indices 114181+1))
      114182 (s.indices 114182+1)
    registers:=Function.update s.registers 21 ((s.registers 21)^2)
    memory:=Function.update s.memory (s.indices 114182) (s.registers 21)}

def finished (s : MachineState) : MachineState :=
  {s with
    pc:=12
    indices:=Function.update s.indices 31 (s.indices 114182)}

def ProtectedIndex (i : ℕ) : Prop := i≠114161 ∧ i≠114180 ∧ i≠114181 ∧ i≠114182 ∧ i≠114185

structure Cache (initial : MachineState) (j : ℕ) (s : MachineState) : Prop where
  maximum : s.registers 14=initial.registers 14
  power : s.registers 21=powerValue j
  depth : s.indices 114181=j
  base : s.indices 114180=tableBase initial
  pointer : s.indices 114182=tableBase initial+j
  one : s.indices 114161=1
  zero : s.indices 114185=0
  memory : s.memory=memoryAfter initial.memory (tableBase initial) j
  metadata : ∀ i,ProtectedIndex i → s.indices i=initial.indices i
  reals : ∀ i,i≠21 → s.registers i=initial.registers i

theorem program_length : powerProgram.length=13 := by decide

theorem initialize_execute (s : MachineState) (hp : s.pc=0) :
    execute powerProgram 6 s=some (initialized s) := by
  simp [execute,step,powerProgram,hp,initialized,tableBase]

theorem initialize_cache (initial : MachineState) : Cache initial 0 (initialized initial) := by
  constructor
  · simp [initialized]
  · simp [initialized,powerValue_zero]
  · simp [initialized]
  · simp [initialized]
  · simp [initialized]
  · simp [initialized]
  · simp [initialized]
  · rfl
  · intro i hi
    rcases hi with ⟨h1,h2,h3,h4,h5⟩
    simp [initialized,h1,h2,h3,h4,h5]
  · intro i hi
    simp [initialized,hi]

theorem loop_step_execute (s : MachineState) (hp : s.pc=6) (hOne : s.indices 114161=1)
    (hGuard : s.registers 21 ≤ s.registers 14) :
    execute powerProgram 5 s=some (nextState s) := by
  have hh : ¬s.registers 14<s.registers 21 := not_lt_of_ge hGuard
  simp [execute,step,powerProgram,hp,hOne,hh,nextState,pow_two]

theorem cache_next {initial s : MachineState} {j : ℕ} (h : Cache initial j s) :
    Cache initial (j+1) (nextState s) := by
  constructor
  · simpa only [nextState,Function.update_apply,show (14:ℕ)≠21 by decide,if_false] using h.maximum
  · simp only [nextState,Function.update_self,h.power,powerValue_square]
  · simp [nextState,h.depth]
  · simpa only [nextState,Function.update_apply,show (114180:ℕ)≠114182 by decide,
      show (114180:ℕ)≠114181 by decide,if_false] using h.base
  · simp [nextState,h.pointer,Nat.add_assoc]
  · simpa only [nextState,Function.update_apply,show (114161:ℕ)≠114182 by decide,
      show (114161:ℕ)≠114181 by decide,if_false] using h.one
  · simpa only [nextState,Function.update_apply,show (114185:ℕ)≠114182 by decide,
      show (114185:ℕ)≠114181 by decide,if_false] using h.zero
  · change Function.update s.memory (s.indices 114182) (s.registers 21)=_
    rw [h.memory,h.pointer,h.power]
    rfl
  · intro i hi
    have h1 : i≠114181 := hi.2.2.1
    have h2 : i≠114182 := hi.2.2.2.1
    simpa only [nextState,Function.update_apply,h1,h2,if_false] using h.metadata i hi
  · intro i hi
    simpa only [nextState,Function.update_apply,hi,if_false] using h.reals i hi

theorem finish_execute (s : MachineState) (hp : s.pc=6) (hZero : s.indices 114185=0)
    (hGuard : s.registers 14<s.registers 21) : execute powerProgram 2 s=some (finished s) := by
  simp [execute,step,powerProgram,hp,hZero,hGuard,finished]

theorem program_halted (s : MachineState) : Halted powerProgram (finished s) := by
  simp [Halted,powerProgram,finished]

theorem cache_pc_transfer {initial s : MachineState} {j : ℕ} (h : Cache initial j s) (pc : ℕ) :
    Cache initial j {s with pc:=pc} := by exact {h with}

end NLAIndividualReferenceSelectorPowerState
end
