module

public import SpectralRegularisation.Implementation.QuotientFFTCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTCached
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAQuotientFFTProgram NLAQuotientFFTCalls

structure Initialized (ell D step source arena : ℕ) (s : MachineState) : Prop where
  exponent_eq : s.indices 63100=ell
  dim_eq : s.indices 63101=D
  step_eq : s.indices 63102=step
  source_eq : s.indices 63103=source
  arena_eq : s.indices 63104=arena
  counter_eq : s.indices 63105=0
  width_eq : s.indices 63106=1
  current_eq : s.indices 63107=source
  destination_eq : s.indices 63108=arena
  zero_eq : s.indices 63190=0
  one_eq : s.indices 63191=1
  two_eq : s.indices 63192=2
  power_input : s.indices 62300=ell

structure Cached (ell D step source arena L stage width groups current dest other : ℕ)
    (s : MachineState) : Prop where
  exponent_eq : s.indices 63100=ell
  dim_eq : s.indices 63101=D
  step_eq : s.indices 63102=step
  source_eq : s.indices 63103=source
  arena_eq : s.indices 63104=arena
  counter_eq : s.indices 63105=stage
  width_eq : s.indices 63106=width
  current_eq : s.indices 63107=current
  destination_eq : s.indices 63108=dest
  other_eq : s.indices 63109=other
  length_eq : s.indices 63110=L
  count_eq : s.indices 63111=L*D
  span_eq : s.indices 63112=2*(L*D)
  groups_eq : s.indices 63113=groups
  end_eq : s.indices 63116=arena+4*(L*D)
  zero_eq : s.indices 63190=0
  one_eq : s.indices 63191=1
  two_eq : s.indices 63192=2

def cacheKeys : List ℕ :=
  [63100,63101,63102,63103,63104,63105,63106,63107,63108,63109,63110,63111,63112,63113,63116,63190,63191,63192]

theorem cached_transfer (ell D step source arena L stage width groups current dest other : ℕ)
    (s u : MachineState) (h : Cached ell D step source arena L stage width groups current dest other s)
    (hi : ∀i,i ∈ cacheKeys → u.indices i=s.indices i) :
    Cached ell D step source arena L stage width groups current dest other u := by
  exact ⟨(hi 63100 (by simp [cacheKeys])).trans h.exponent_eq,(hi 63101 (by simp [cacheKeys])).trans h.dim_eq,
    (hi 63102 (by simp [cacheKeys])).trans h.step_eq,(hi 63103 (by simp [cacheKeys])).trans h.source_eq,
    (hi 63104 (by simp [cacheKeys])).trans h.arena_eq,(hi 63105 (by simp [cacheKeys])).trans h.counter_eq,
    (hi 63106 (by simp [cacheKeys])).trans h.width_eq,(hi 63107 (by simp [cacheKeys])).trans h.current_eq,
    (hi 63108 (by simp [cacheKeys])).trans h.destination_eq,(hi 63109 (by simp [cacheKeys])).trans h.other_eq,
    (hi 63110 (by simp [cacheKeys])).trans h.length_eq,(hi 63111 (by simp [cacheKeys])).trans h.count_eq,
    (hi 63112 (by simp [cacheKeys])).trans h.span_eq,(hi 63113 (by simp [cacheKeys])).trans h.groups_eq,
    (hi 63116 (by simp [cacheKeys])).trans h.end_eq,(hi 63190 (by simp [cacheKeys])).trans h.zero_eq,
    (hi 63191 (by simp [cacheKeys])).trans h.one_eq,(hi 63192 (by simp [cacheKeys])).trans h.two_eq⟩

theorem initialized_transfer (ell D step source arena : ℕ) (s u : MachineState)
    (h : Initialized ell D step source arena s)
    (hi : ∀i,i < 62301 ∨ 62305 ≤ i → u.indices i=s.indices i) :
    Initialized ell D step source arena u := by
  exact ⟨(hi _ (by omega)).trans h.exponent_eq,(hi _ (by omega)).trans h.dim_eq,
    (hi _ (by omega)).trans h.step_eq,(hi _ (by omega)).trans h.source_eq,
    (hi _ (by omega)).trans h.arena_eq,(hi _ (by omega)).trans h.counter_eq,
    (hi _ (by omega)).trans h.width_eq,(hi _ (by omega)).trans h.current_eq,
    (hi _ (by omega)).trans h.destination_eq,(hi _ (by omega)).trans h.zero_eq,
    (hi _ (by omega)).trans h.one_eq,(hi _ (by omega)).trans h.two_eq,
    (hi _ (by omega)).trans h.power_input⟩

theorem setup_initialized (ell D step source arena : ℕ) (s : MachineState)
    (he : s.indices 63000=ell) (hD : s.indices 63001=D) (hs : s.indices 63002=step)
    (hsrc : s.indices 63003=source) (ha : s.indices 63004=arena) :
    Initialized ell D step source arena (run setupAssignments s) := by
  constructor <;> simp [setupAssignments,run,applyAssignment,value,destination,he,hD,hs,hsrc,ha]

theorem allocation_cached (ell D step source arena L : ℕ) (s : MachineState)
    (h : Initialized ell D step source arena s) (hL : s.indices 62301=L) :
    Cached ell D step source arena L 0 1 L source arena (arena+2*(L*D))
      (run allocationAssignments s) := by
  constructor <;> simp [allocationAssignments,run,applyAssignment,value,destination,h.exponent_eq,
    h.dim_eq,h.step_eq,h.source_eq,h.arena_eq,h.counter_eq,h.width_eq,h.current_eq,h.destination_eq,
    h.zero_eq,h.one_eq,h.two_eq,hL] <;> ring

theorem half_prepared (ell D step source arena L stage width groups current dest other : ℕ)
    (s : MachineState) (h : Cached ell D step source arena L stage width groups current dest other s) :
    Cached ell D step source arena L stage width groups current dest other (run halfAssignments s) ∧
      (run halfAssignments s).indices 62200=groups := by
  constructor
  · apply cached_transfer ell D step source arena L stage width groups current dest other s _ h
    intro i hi
    apply run_index_outside
    intro a ha
    simp only [halfAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
    subst a
    simp [cacheKeys] at hi
    simp only [destination]
    omega
  · simp [halfAssignments,run,applyAssignment,value,destination,h.groups_eq,h.zero_eq]

theorem stage_prepared (ell D step source arena L stage width groups current dest other : ℕ)
    (s : MachineState) (h : Cached ell D step source arena L stage width groups current dest other s) :
    Cached ell D step source arena L stage width groups current dest other (run stageAssignments s) ∧
      let u:=run stageAssignments s
      u.indices 63114=s.indices 62201 ∧ u.indices 55100=D ∧ u.indices 55101=width ∧
        u.indices 55102=s.indices 62201 ∧ u.indices 55103=step ∧
        u.indices 55104=current ∧ u.indices 55105=dest := by
  constructor
  · apply cached_transfer ell D step source arena L stage width groups current dest other s _ h
    intro i hi
    apply run_index_outside
    intro a ha
    have hd : destination a=63114 ∨ destination a < 56000 := by
      simp only [stageAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [destination]
    simp [cacheKeys] at hi
    omega
  · dsimp only
    simp [stageAssignments,run,applyAssignment,value,destination,h.dim_eq,h.width_eq,
      h.step_eq,h.current_eq,h.destination_eq,h.zero_eq]

theorem advance_cached (half power : Program)
    (ell D step source arena L stage width groups current dest other next : ℕ)
    (s : MachineState) (h : Cached ell D step source arena L stage width groups current dest other s)
    (hn : s.indices 63114=next) :
    Cached ell D step source arena L (stage+1) (2*width) next dest other dest
      (countedLoopBump (run advanceAssignments s) 63105 63191 (address half power 3)) := by
  constructor <;> simp [countedLoopBump,advanceAssignments,run,applyAssignment,value,destination,
    h.exponent_eq,h.dim_eq,h.step_eq,h.source_eq,h.arena_eq,h.counter_eq,h.width_eq,h.current_eq,
    h.destination_eq,h.other_eq,h.length_eq,h.count_eq,h.span_eq,h.groups_eq,h.end_eq,
    h.zero_eq,h.one_eq,h.two_eq,hn,Nat.mul_comm]

theorem return_ready (ell D step source arena L stage width groups current dest other : ℕ)
    (s : MachineState) (h : Cached ell D step source arena L stage width groups current dest other s) :
    let u:=run returnAssignments s
    u.indices 0=L ∧ u.indices 1=D ∧ u.indices 2=step ∧ u.indices 15=current ∧
      u.indices 16=arena ∧ u.indices 17=arena+4*(L*D) ∧ u.indices 18=arena+4*(L*D) := by
  simp [returnAssignments,run,applyAssignment,value,destination,h.length_eq,h.dim_eq,h.step_eq,
    h.current_eq,h.arena_eq,h.end_eq,h.zero_eq]

end NLAQuotientFFTCached
