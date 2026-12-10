module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortFromExitWork
public import SpectralRegularisation.Implementation.RootBatchSortedPrecisionFieldsWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentParameterFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecisionMachine NLARootRecurrentSelector NLARootReferenceContinuation

theorem sorted_source_frame {s f : MachineState} {n t : ℕ}
    (ex : execute tableAndSort t {s with pc:=0}=some f)
    (front : f.indices 31=s.indices 31+6*n)
    (memory : ∀ x, x<s.indices 31 → f.memory x=s.memory x) : Frame s f := by
  refine ⟨memory,by omega,?_⟩
  intro i port
  have keep : programKeepsIndex tableAndSort i := by
    simp only [referencePort,List.mem_cons,List.not_mem_nil,or_false] at port
    rcases port with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold programKeepsIndex <;> decide
  exact execute_keeps_index tableAndSort i t {s with pc:=0} f keep ex

theorem sorted_original_sources {p:Parameters} {A base : CMatrix p.n} {k t : ℕ}
    {b ready selected f : MachineState} (obs : RoundObservation p A base k b ready selected)
    (ex : execute tableAndSort t {selected with pc:=0}=some f)
    (front : f.indices 31=selected.indices 31+6*p.n)
    (memory : ∀ x, x<selected.indices 31 → f.memory x=selected.memory x) :
    physicalX p.n f=physicalX p.n b ∧ physicalW p.n f=physicalW p.n b ∧
      physicalValues p.n f=physicalValues p.n b := by
  have after := sorted_source_frame ex front memory
  have joint : Frame b f := ⟨fun x h => (after.old_memory x (h.trans_le obs.frame.grows)).trans
    (obs.frame.old_memory x h),obs.frame.grows.trans after.grows,
    fun i hi => (after.ports i hi).trans (obs.frame.ports i hi)⟩
  exact (read_after_selector joint obs.live).2.2

end NLARootBatch.ReferenceTransport
end
