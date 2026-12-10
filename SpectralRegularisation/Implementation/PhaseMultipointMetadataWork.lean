module

public import SpectralRegularisation.Implementation.PhaseMultipointProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseMultipointMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPhaseMultipointProgram

structure Cache (N psrc B : ℕ) (s : MachineState) : Prop where
  count : s.indices 38000=N
  source_eq : s.indices 38001=psrc
  points : s.indices 38002=B
  arena : s.indices 38003=evaluationArena N B
  mesh_eq : s.indices 38004=mesh N
  samples : s.indices 38005=sampleCount N
  meshPlus : s.indices 38008=mesh N+1
  pointWords : s.indices 38009=2*sampleCount N
  zero : s.indices 38010=0
  one : s.indices 38011=1
  two : s.indices 38012=2
  four : s.indices 38013=4
  hundred : s.indices 38014=100

theorem setup_safe : NLANaturalIndexSSA.Safe setupAssignments := by decide

theorem setup_cache (N psrc B : ℕ) (s : MachineState)
    (hN : s.indices 0=N) (hP : s.indices 15=psrc) (hB : s.indices 17=B) :
    Cache N psrc B (run setupAssignments s) := by
  constructor <;> simp [setupAssignments,run,applyAssignment,value,destination,hN,hP,hB,mesh,sampleCount,evaluationArena]

theorem setup_index_frame (s : MachineState) :
    ∀ i : ℕ, 38100 ≤ i → (run setupAssignments s).indices i=s.indices i := by
  have hw : ∀ a∈setupAssignments,destination a<38100 := by simp [setupAssignments,destination]
  intro i hi
  apply run_index_outside
  intro a ha
  have h:=hw a ha
  omega

theorem cache_transfer (N psrc B : ℕ) (s t : MachineState) (h : Cache N psrc B s)
    (hi : ∀ i : ℕ, 38000 ≤ i → t.indices i=s.indices i) : Cache N psrc B t := by
  constructor
  · exact (hi _ (by omega)).trans h.count
  · exact (hi _ (by omega)).trans h.source_eq
  · exact (hi _ (by omega)).trans h.points
  · exact (hi _ (by omega)).trans h.arena
  · exact (hi _ (by omega)).trans h.mesh_eq
  · exact (hi _ (by omega)).trans h.samples
  · exact (hi _ (by omega)).trans h.meshPlus
  · exact (hi _ (by omega)).trans h.pointWords
  · exact (hi _ (by omega)).trans h.zero
  · exact (hi _ (by omega)).trans h.one
  · exact (hi _ (by omega)).trans h.two
  · exact (hi _ (by omega)).trans h.four
  · exact (hi _ (by omega)).trans h.hundred

def cacheSlots : List ℕ := [38000,38001,38002,38003,38004,38005,38008,38009,38010,38011,38012,38013,38014]

theorem cache_transfer_slots (N psrc B : ℕ) (s t : MachineState) (h : Cache N psrc B s)
    (hi : ∀ i∈cacheSlots,t.indices i=s.indices i) : Cache N psrc B t := by
  constructor
  · exact (hi _ (by simp [cacheSlots])).trans h.count
  · exact (hi _ (by simp [cacheSlots])).trans h.source_eq
  · exact (hi _ (by simp [cacheSlots])).trans h.points
  · exact (hi _ (by simp [cacheSlots])).trans h.arena
  · exact (hi _ (by simp [cacheSlots])).trans h.mesh_eq
  · exact (hi _ (by simp [cacheSlots])).trans h.samples
  · exact (hi _ (by simp [cacheSlots])).trans h.meshPlus
  · exact (hi _ (by simp [cacheSlots])).trans h.pointWords
  · exact (hi _ (by simp [cacheSlots])).trans h.zero
  · exact (hi _ (by simp [cacheSlots])).trans h.one
  · exact (hi _ (by simp [cacheSlots])).trans h.two
  · exact (hi _ (by simp [cacheSlots])).trans h.four
  · exact (hi _ (by simp [cacheSlots])).trans h.hundred

theorem cache_run (N psrc B : ℕ) (s : MachineState) (args : List Assignment)
    (h : Cache N psrc B s) (hKeeps : ∀ a∈args,destination a∉cacheSlots) :
    Cache N psrc B (run args s) := by
  apply cache_transfer_slots N psrc B s (run args s) h
  intro i hi
  apply run_index_outside
  intro a ha hn
  apply hKeeps a ha
  simpa only [←hn] using hi

end NLAPhaseMultipointMetadata
