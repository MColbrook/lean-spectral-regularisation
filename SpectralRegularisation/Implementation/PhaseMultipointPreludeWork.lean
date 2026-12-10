module

public import SpectralRegularisation.Implementation.PhaseMultipointCodeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseMultipointPrelude
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPhaseMultipointProgram NLAPhaseMultipointMetadata NLAPhaseMultipointCode

theorem setup_execute (k N psrc B : ℕ) (s : MachineState) (hp : s.pc=0)
    (hN : s.indices 0=N) (hP : s.indices 15=psrc) (hB : s.indices 17=B) :
    ∃ f, execute (phaseProgram k) 14 s=some f ∧ f.pc=address k 1 ∧
      Cache N psrc B f ∧ f.memory=s.memory ∧ f.registers=s.registers ∧
      (∀ i : ℕ, 38100 ≤ i → f.indices i=s.indices i) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨he,hh,hpc⟩:=program_correct setupAssignments initial rfl
  have he' : execute (program setupAssignments) 13 initial=some (run setupAssignments initial) := by
    simpa only [setupAssignments_length] using he
  have hc:=execute_call k 0 1 (program setupAssignments) (by decide) rfl s (run setupAssignments initial)
    (by simpa only [address,List.take_zero,List.sum_nil] using hp) 13 he' hh
  refine ⟨callResult k 1 (run setupAssignments initial),hc,rfl,?_,?_,?_,?_⟩
  · exact cache_transfer_slots N psrc B (run setupAssignments initial) _
      (setup_cache N psrc B initial hN hP hB) (by intro i hi;rfl)
  · exact run_memory setupAssignments initial
  · exact run_reals setupAssignments initial
  · exact setup_index_frame initial

theorem assignments_execute (k N psrc B b next : ℕ) (args : List Assignment) (hb : b<9)
    (hBlock : block k b=call k b next (program args))
    (hKeeps : ∀ a∈args,destination a∉cacheSlots) (hWrites : ∀ a∈args,destination a<38100)
    (s : MachineState) (hp : s.pc=address k b) (hCache : Cache N psrc B s) :
    ∃ f,execute (phaseProgram k) (args.length+1) s=some f ∧ f.pc=address k next ∧
      Cache N psrc B f ∧ f.memory=s.memory ∧ f.registers=s.registers ∧
      f.indices=(run args {s with pc:=0}).indices ∧
      (∀ i : ℕ, 38100 ≤ i → f.indices i=s.indices i) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨he,hh,hpc⟩:=program_correct args initial rfl
  have hc:=execute_call k b next (program args) hb hBlock s (run args initial) hp args.length he hh
  have hiCache : Cache N psrc B initial := cache_transfer_slots N psrc B s initial hCache (by intro i hi;rfl)
  refine ⟨callResult k next (run args initial),hc,rfl,?_,?_,?_,rfl,?_⟩
  · exact cache_transfer_slots N psrc B (run args initial) _ (cache_run N psrc B initial args hiCache hKeeps) (by intro i hi;rfl)
  · exact run_memory args initial
  · exact run_reals args initial
  · intro i hi
    apply run_index_outside
    intro a ha
    have h:=hWrites a ha
    omega

theorem grid_ready (N psrc B : ℕ) (s : MachineState) (h : Cache N psrc B s) :
    (run gridAssignments s).indices 0=mesh N ∧ (run gridAssignments s).indices 5=B := by
  simp [gridAssignments,run,applyAssignment,value,destination,h.mesh_eq,h.points,h.zero]

theorem multipoint_ready (N psrc B : ℕ) (s : MachineState) (h : Cache N psrc B s) :
    (run multipointAssignments s).indices 0=N ∧ (run multipointAssignments s).indices 1=sampleCount N ∧
    (run multipointAssignments s).indices 15=psrc ∧ (run multipointAssignments s).indices 16=B ∧
    (run multipointAssignments s).indices 17=evaluationArena N B := by
  simp [multipointAssignments,run,applyAssignment,value,destination,h.count,h.samples,h.source_eq,h.points,h.arena,h.zero]

theorem argmax_ready (N psrc B : ℕ) (s : MachineState) (h : Cache N psrc B s) :
    (run argmaxAssignments s).indices 0=sampleCount N ∧
    (run argmaxAssignments s).indices 5=s.indices 2636 ∧
    (run argmaxAssignments s).indices 38006=s.indices 2636 := by
  simp [argmaxAssignments,run,applyAssignment,value,destination,h.samples,h.zero]

end NLAPhaseMultipointPrelude
