module

public import SpectralRegularisation.Implementation.FastL1RecordMergeMachineWork

@[expose] public section

/-! Literal lexicographic comparison paths and their complete frames.
Keys, labels and payloads are actual three-word memory reads. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordCompareSteps
open DeterministicSpectralRegularisation NLAFastL1RecordMergeMachine

structure Frame (initial final : MachineState) : Prop where
  memory : final.memory=initial.memory
  indices : ∀ i,i≠114340 → i≠114341 → final.indices i=initial.indices i
  reals : ∀ i,6 ≤ i → final.registers i=initial.registers i

theorem Frame.pc {initial final : MachineState} (h : Frame initial final) (pc : ℕ) :
    Frame initial {final with pc:=pc} := by exact {h with}

theorem Frame.trans {initial middle final : MachineState}
    (h : Frame initial middle) (g : Frame middle final) : Frame initial final := by
  exact ⟨g.memory.trans h.memory,fun i hi hj=>(g.indices i hi hj).trans (h.indices i hi hj),
    fun i hi=>(g.reals i hi).trans (h.reals i hi)⟩

theorem keys_frame (s : MachineState) : Frame s (loadedKeys s) := by
  refine ⟨rfl,fun _ _ _=>rfl,?_⟩
  intro i hi
  have h0 : i≠0:=by omega
  have h3 : i≠3:=by omega
  simp [loadedKeys,h0,h3]

theorem labels_frame (s : MachineState) : Frame s (loadedLabels s) := by
  refine ⟨rfl,?_,?_⟩
  · intro i h340 h341
    simp [loadedLabels,h340,h341]
  · intro i hi
    have h1 : i≠1:=by omega
    have h4 : i≠4:=by omega
    simp [loadedLabels,h1,h4]

theorem payloads_frame (s : MachineState) : Frame s (loadedPayloads s) := by
  refine ⟨rfl,?_,?_⟩
  · intro i h340 h341
    simp [loadedPayloads,h340,h341]
  · intro i hi
    have h2 : i≠2:=by omega
    have h5 : i≠5:=by omega
    simp [loadedPayloads,h2,h5]

theorem key_left_execute (s : MachineState) (hp : s.pc=15)
    (h : s.memory (s.indices 114330)<s.memory (s.indices 114331)) :
    execute mergeProgram 4 s=some {loadedKeys s with pc:=30} := by
  simp [execute,step,mergeProgram,hp,loadedKeys,h,not_lt_of_ge h.le]

theorem key_right_execute (s : MachineState) (hp : s.pc=15)
    (h : s.memory (s.indices 114331)<s.memory (s.indices 114330)) :
    execute mergeProgram 3 s=some {loadedKeys s with pc:=32} := by
  simp [execute,step,mergeProgram,hp,loadedKeys,h]

theorem key_equal_execute (s : MachineState) (hp : s.pc=15)
    (h : s.memory (s.indices 114330)=s.memory (s.indices 114331)) :
    execute mergeProgram 4 s=some {loadedKeys s with pc:=19} := by
  simp [execute,step,mergeProgram,hp,loadedKeys,h]

theorem label_left_execute (s : MachineState) (hp : s.pc=19) (ho : s.indices 114337=1)
    (h : s.memory (s.indices 114330+1)<s.memory (s.indices 114331+1)) :
    execute mergeProgram 6 s=some {loadedLabels s with pc:=30} := by
  simp [execute,step,mergeProgram,hp,ho,loadedLabels,h,not_lt_of_ge h.le]

theorem label_right_execute (s : MachineState) (hp : s.pc=19) (ho : s.indices 114337=1)
    (h : s.memory (s.indices 114331+1)<s.memory (s.indices 114330+1)) :
    execute mergeProgram 5 s=some {loadedLabels s with pc:=32} := by
  simp [execute,step,mergeProgram,hp,ho,loadedLabels,h]

theorem label_equal_execute (s : MachineState) (hp : s.pc=19) (ho : s.indices 114337=1)
    (h : s.memory (s.indices 114330+1)=s.memory (s.indices 114331+1)) :
    execute mergeProgram 6 s=some {loadedLabels s with pc:=25} := by
  simp [execute,step,mergeProgram,hp,ho,loadedLabels,h]

theorem payload_left_execute (s : MachineState) (hp : s.pc=25) (ho : s.indices 114337=1)
    (h : s.memory (s.indices 114340+1) ≤ s.memory (s.indices 114341+1)) :
    execute mergeProgram 5 s=some {loadedPayloads s with pc:=30} := by
  simp [execute,step,mergeProgram,hp,ho,loadedPayloads,not_lt_of_ge h]

theorem payload_right_execute (s : MachineState) (hp : s.pc=25) (ho : s.indices 114337=1)
    (h : s.memory (s.indices 114341+1)<s.memory (s.indices 114340+1)) :
    execute mergeProgram 5 s=some {loadedPayloads s with pc:=32} := by
  simp [execute,step,mergeProgram,hp,ho,loadedPayloads,h]

end NLAFastL1RecordCompareSteps
end
