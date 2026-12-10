module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Actual seven-instruction pure natural power kernel. Input base850 and
exponent851 are unchanged; output852/counter853/one854 are private107xxx.
Its exact3*exponent+4 charged clock includes the final guard and excludes
only the fetched halt, as in the ordinary machine definition. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPhaseNatPower
open DeterministicSpectralRegularisation

def powerProgram : Program := [
  .indexLiteral 107852 1 1,.indexLiteral 107853 0 2,.indexLiteral 107854 1 3,
  .indexBranchLT 107853 107851 4 6,.indexMul 107852 107852 107850 5,
  .indexAdd 107853 107853 107854 3,.halt]

def prepared (s : MachineState) : MachineState :=
  {s with pc:=3,indices:=Function.update (Function.update
    (Function.update s.indices 107852 1) 107853 0) 107854 1}

def loopNext (s : MachineState) : MachineState :=
  {s with pc:=3,indices:=Function.update (Function.update s.indices
    107852 (s.indices 107852*s.indices 107850)) 107853 (s.indices 107853+s.indices 107854)}

structure Ready (initial : MachineState) (j : ℕ) (state : MachineState) : Prop where
  pc : state.pc=3
  memory : state.memory=initial.memory
  reals : state.registers=initial.registers
  indices : ∀ i,i≠107852 → i≠107853 → i≠107854 → state.indices i=initial.indices i
  value : state.indices 107852=(initial.indices 107850)^j
  count : state.indices 107853=j
  one : state.indices 107854=1

structure Result (initial final : MachineState) : Prop where
  memory : final.memory=initial.memory
  reals : final.registers=initial.registers
  indices : ∀ i,i≠107852 → i≠107853 → i≠107854 → final.indices i=initial.indices i
  value : final.indices 107852=(initial.indices 107850)^(initial.indices 107851)
  count : final.indices 107853=initial.indices 107851

theorem program_length : powerProgram.length=7 := rfl

theorem prepared_ready (initial : MachineState) : Ready initial 0 (prepared initial) := by
  refine ⟨rfl,rfl,rfl,?_,by simp [prepared],by simp [prepared],by simp [prepared]⟩
  intro i h852 h853 h854
  simp [prepared,Function.update_of_ne h852,Function.update_of_ne h853,Function.update_of_ne h854]

theorem prepare_execute (initial : MachineState) (hp : initial.pc=0) :
    execute powerProgram 3 initial=some (prepared initial) := by
  simp [execute,step,powerProgram,hp,prepared]

theorem Ready.next {initial state : MachineState} {j : ℕ} (h : Ready initial j state) :
    Ready initial (j+1) (loopNext state) := by
  have hBase : state.indices 107850=initial.indices 107850 := h.indices _ (by decide) (by decide) (by decide)
  refine ⟨rfl,h.memory,h.reals,?_,?_,?_,?_⟩
  · intro i h852 h853 h854
    simpa [loopNext,Function.update_of_ne h852,Function.update_of_ne h853] using h.indices i h852 h853 h854
  · simp [loopNext,h.value,hBase,pow_succ]
  · simp [loopNext,h.count,h.one]
  · simpa [loopNext] using h.one

theorem step_execute {initial state : MachineState} {j : ℕ} (h : Ready initial j state)
    (hj : j < initial.indices 107851) : execute powerProgram 3 state=some (loopNext state) := by
  have hE : state.indices 107851=initial.indices 107851 := h.indices _ (by decide) (by decide) (by decide)
  simp [execute,step,powerProgram,h.pc,h.count,hE,hj,loopNext]

theorem stop_execute {initial state : MachineState}
    (h : Ready initial (initial.indices 107851) state) :
    execute powerProgram 1 state=some {state with pc:=6} := by
  have hE : state.indices 107851=initial.indices 107851 := h.indices _ (by decide) (by decide) (by decide)
  simp [execute,step,powerProgram,h.pc,h.count,hE]

theorem stopped_halted (state : MachineState) : Halted powerProgram {state with pc:=6} := rfl

theorem loop_complete (initial : MachineState) (remaining : ℕ) :
    ∀ (j : ℕ) (state : MachineState),j+remaining=initial.indices 107851 → Ready initial j state →
      ∃ final,execute powerProgram (3*remaining+1) state=some final ∧ Halted powerProgram final ∧
        final.pc=6 ∧ Result initial final := by
  induction remaining with
  | zero =>
    intro j state hj h
    have he : j=initial.indices 107851 := by omega
    subst j
    exact ⟨{state with pc:=6},by simpa using stop_execute h,stopped_halted state,rfl,
      ⟨h.memory,h.reals,h.indices,h.value,h.count⟩⟩
  | succ remaining ih =>
    intro j state hj h
    have hStep:=step_execute h (by omega)
    obtain ⟨final,he,hh,hpc,hr⟩:=ih (j+1) (loopNext state) (by omega) h.next
    refine ⟨final,?_,hh,hpc,hr⟩
    rw [show 3*(remaining+1)+1=3+(3*remaining+1) by omega,execute_add,hStep,Option.bind_some]
    exact he

theorem powerProgram_correct (initial : MachineState) (hp : initial.pc=0) :
    ∃ final,execute powerProgram (3*initial.indices 107851+4) initial=some final ∧
      Halted powerProgram final ∧ final.pc=6 ∧ Result initial final := by
  have hP:=prepare_execute initial hp
  obtain ⟨final,he,hh,hpc,hr⟩:=loop_complete initial (initial.indices 107851) 0
    (prepared initial) (by omega) (prepared_ready initial)
  refine ⟨final,?_,hh,hpc,hr⟩
  rw [show 3*initial.indices 107851+4=3+(3*initial.indices 107851+1) by omega,
    execute_add,hP,Option.bind_some]
  exact he

end NLARootPhaseNatPower
end
