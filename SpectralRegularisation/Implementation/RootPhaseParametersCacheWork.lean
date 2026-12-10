module

public import SpectralRegularisation.Implementation.RootPhaseParametersProgramWork
public import SpectralRegularisation.Implementation.RootPhaseParametersDataWork

@[expose] public section

/-! Physical cache/frame consumers for the fixed phase controller.
Every cache is established by executed ordinary setup and transported
through the actual natural power kernel; it is never a raw caller oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPhaseParametersCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootPhaseParametersProgram

def Protected (i : ℕ) : Prop := i≠107700 ∧ i≠107710 ∧ (i<107801 ∨ 108000 ≤ i)

def Stable (i : ℕ) : Prop := Protected i ∨ i∈[107801,107807,107808,107809]

structure Cache (initial state : MachineState) : Prop where
  memory : state.memory=initial.memory
  reals : state.registers=initial.registers
  indices : ∀ i,Protected i → state.indices i=initial.indices i
  dimension : state.indices 0=initial.indices 0
  depth : state.indices 107800=initial.indices 107800
  n : state.indices 107801=initial.indices 0
  zero : state.indices 107808=0
  one : state.indices 107807=1
  two : state.indices 107809=2

theorem Cache.pc {initial state : MachineState} (h : Cache initial state) (pc : ℕ) :
    Cache initial {state with pc:=pc} := by exact {h with}

theorem Cache.initial_pc {initial state : MachineState} {pc : ℕ}
    (h : Cache {initial with pc:=pc} state) : Cache initial state := by exact {h with}

theorem Cache.transfer {initial before after : MachineState} (h : Cache initial before)
    (hm : after.memory=before.memory) (hr : after.registers=before.registers)
    (hi : ∀ i,Stable i → after.indices i=before.indices i) : Cache initial after := by
  refine {
    memory:=hm.trans h.memory
    reals:=hr.trans h.reals
    indices:=fun i hp=>(hi i (Or.inl hp)).trans (h.indices i hp)
    dimension:=(hi 0 (Or.inl (by unfold Protected; decide))).trans h.dimension
    depth:=(hi 107800 (Or.inl (by unfold Protected; decide))).trans h.depth
    n:=(hi 107801 (Or.inr (by simp))).trans h.n
    zero:=(hi 107808 (Or.inr (by simp))).trans h.zero
    one:=(hi 107807 (Or.inr (by simp))).trans h.one
    two:=(hi 107809 (Or.inr (by simp))).trans h.two}

theorem assignment_indices (args : List Assignment)
    (hargs : ∀ a∈args,destination a=107700 ∨ destination a=107710 ∨
      (107801 ≤ destination a ∧ destination a<108000))
    (state : MachineState) (i : ℕ) (hi : Protected i) :
    (run args state).indices i=state.indices i := by
  apply run_index_outside
  intro a ha
  have h:=hargs a ha
  unfold Protected at hi
  omega

theorem Cache.after_setup {initial state : MachineState} (h : Cache initial state)
    (args : List Assignment)
    (hargs : ∀ a∈args,destination a=107700 ∨ destination a=107710 ∨
      (107801 ≤ destination a ∧ destination a<108000))
    (hkeep : ∀ a∈args,∀ i∈[107801,107807,107808,107809],i≠destination a) :
    Cache initial (run args state) := by
  apply h.transfer (run_memory args state) (run_reals args state)
  intro i hi
  rcases hi with hp|hp
  · exact assignment_indices args hargs state i hp
  · exact run_index_outside args state i (fun a ha=>hkeep a ha i hp)

theorem initial_cache (initial : MachineState) : Cache initial (run initialAssignments initial) := by
  refine {
    memory:=run_memory initialAssignments initial
    reals:=run_reals initialAssignments initial
    indices:=?_
    dimension:=?_
    depth:=?_
    n:=?_
    zero:=?_
    one:=?_
    two:=?_}
  · intro i hi
    apply assignment_indices initialAssignments _ initial i hi
    simp [initialAssignments,destination]
  · simpa using assignment_indices initialAssignments
      (by simp [initialAssignments,destination]) initial 0 (by unfold Protected; decide)
  · simpa using assignment_indices initialAssignments
      (by simp [initialAssignments,destination]) initial 107800 (by unfold Protected; decide)
  · simp [initialAssignments,run,applyAssignment,value,destination]
  · simp [initialAssignments,run,applyAssignment,value,destination]
  · simp [initialAssignments,run,applyAssignment,value,destination]
  · simp [initialAssignments,run,applyAssignment,value,destination]

theorem initial_outputs (initial : MachineState) :
    (run initialAssignments initial).indices 107700=1 ∧
      (run initialAssignments initial).indices 107710=1 := by
  simp [initialAssignments,run,applyAssignment,value,destination]

theorem Cache.power {initial state after : MachineState} (h : Cache initial state)
    (hp : NLARootPhaseNatPower.Result {state with pc:=0} after) : Cache initial after := by
  apply h.transfer hp.memory hp.reals
  intro i hi
  have h852 : i≠107852 := by
    rcases hi with hi|hi
    · unfold Protected at hi;omega
    · simp at hi;omega
  have h853 : i≠107853 := by
    rcases hi with hi|hi
    · unfold Protected at hi;omega
    · simp at hi;omega
  have h854 : i≠107854 := by
    rcases hi with hi|hi
    · unfold Protected at hi;omega
    · simp at hi;omega
  exact hp.indices i h852 h853 h854

theorem prepared_memory (b next : ℕ) (args : List Assignment) (state : MachineState) :
    (prepared b next args state).memory=state.memory := run_memory args {state with pc:=0}

theorem prepared_reals (b next : ℕ) (args : List Assignment) (state : MachineState) :
    (prepared b next args state).registers=state.registers := run_reals args {state with pc:=0}

theorem prepared_pc (b next : ℕ) (args : List Assignment) (state : MachineState) :
    (prepared b next args state).pc=address next := rfl

theorem setup_execute (b next : ℕ) (args : List Assignment) (hb : b<18)
    (hBlock : block b=call b next (program args)) (state : MachineState) (hp : state.pc=address b) :
    execute phaseProgram (args.length+1) state=some (prepared b next args state) := by
  obtain ⟨he,hh,_⟩:=program_correct args {state with pc:=0} rfl
  exact execute_call b next (program args) hb hBlock state _ hp args.length he hh

end NLARootPhaseParametersCache
end
