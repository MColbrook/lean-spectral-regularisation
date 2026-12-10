module

public import SpectralRegularisation.Implementation.RootSeedReductionProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedReductionMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem Cache.preserved {initial s f : MachineState} (h : Cache initial s)
    (hi : ∀i, cacheIndex i → f.indices i=s.indices i) : Cache initial f :=by
  constructor
  · exact (hi 60200 (by constructor <;> omega)).trans h.count
  · exact (hi 60201 (by constructor <;> omega)).trans h.hbase
  · exact (hi 60202 (by constructor <;> omega)).trans h.ubase
  · exact (hi 60203 (by constructor <;> omega)).trans h.vbase
  · exact (hi 60204 (by constructor <;> omega)).trans h.bits
  · exact (hi 60205 (by constructor <;> omega)).trans h.kbase
  · exact (hi 60206 (by constructor <;> omega)).trans h.wbase
  · exact (hi 60207 (by constructor <;> omega)).trans h.xbase
  · exact (hi 60208 (by constructor <;> omega)).trans h.ybase
  · exact (hi 60209 (by constructor <;> omega)).trans h.zero

theorem Cache.pc_transfer {initial s : MachineState} (h : Cache initial s) (pc : ℕ) :
    Cache initial {s with pc:=pc} := h.preserved (fun _ _ => rfl)

theorem capture_cache (s : MachineState) : Cache s (run captureAssignments s) :=by
  constructor <;> simp [captureAssignments,run,applyAssignment,destination,value]

theorem capture_low (s : MachineState) (i : ℕ) (hi : i < 60200) :
    (run captureAssignments s).indices i=s.indices i :=by
  have hs : ∀a ∈ captureAssignments, 60200 ≤ destination a :=by simp [captureAssignments,destination]
  apply run_index_outside
  intro a ha heq
  have hDest:=hs a ha
  omega

theorem capture_high (s : MachineState) (i : ℕ) (hi : 60300 ≤ i) :
    (run captureAssignments s).indices i=s.indices i :=by
  have hs : ∀a ∈ captureAssignments, destination a ≤ 60209 :=by simp [captureAssignments,destination]
  apply run_index_outside
  intro a ha heq
  have hDest:=hs a ha
  omega

theorem capture_execute (s : MachineState) (hpc : s.pc=0) :
    execute captureProgram 10 s=some (run captureAssignments s) ∧
      Halted captureProgram (run captureAssignments s) :=by
  have h:=program_correct captureAssignments s hpc
  exact ⟨by simpa only [captureProgram,show captureAssignments.length=10 by rfl] using h.1,
    by simpa only [captureProgram] using h.2.1⟩

theorem clip_setup_state {initial s : MachineState} (h : Cache initial s) (hpc : s.pc=0) :
    run clipSetupAssignments s=beforeClipState initial s :=by
  simp [clipSetupAssignments,run,applyAssignment,destination,value,beforeClipState,
    h.count,h.hbase,h.kbase,h.wbase,h.xbase,h.ybase,h.zero,hpc]

theorem restore_state {initial s : MachineState} (h : Cache initial s) (hpc : s.pc=0) :
    run restoreAssignments s=restoredState initial s :=by
  simp [restoreAssignments,run,applyAssignment,destination,value,restoredState,
    h.count,h.hbase,h.ubase,h.vbase,h.bits,h.kbase,h.wbase,h.xbase,h.ybase,h.zero,hpc]

theorem clip_setup_execute {initial s : MachineState} (h : Cache initial s) (hpc : s.pc=0) :
    execute clipSetupProgram 6 s=some (beforeClipState initial s) ∧ Halted clipSetupProgram (beforeClipState initial s) :=by
  have he:=program_correct clipSetupAssignments s hpc
  rw [clip_setup_state h hpc] at he
  exact ⟨he.1,he.2.1⟩

theorem restore_execute {initial s : MachineState} (h : Cache initial s) (hpc : s.pc=0) :
    execute restoreProgram 9 s=some (restoredState initial s) ∧ Halted restoreProgram (restoredState initial s) :=by
  have he:=program_correct restoreAssignments s hpc
  rw [restore_state h hpc] at he
  exact ⟨he.1,he.2.1⟩

theorem setup_cache {initial s : MachineState} (h : Cache initial s) : Cache initial (beforeClipState initial s) :=by
  apply h.preserved
  intro i hi
  simp [beforeClipState,Function.update_apply,show i ≠ 0 by unfold cacheIndex at hi;omega,
    show i ≠ 15 by unfold cacheIndex at hi;omega,show i ≠ 16 by unfold cacheIndex at hi;omega,
    show i ≠ 17 by unfold cacheIndex at hi;omega,show i ≠ 18 by unfold cacheIndex at hi;omega,
    show i ≠ 19 by unfold cacheIndex at hi;omega]

theorem clip_layout (initial s : MachineState) (hL : Layout initial) :
    NLARootSeedKrylovMachine.Layout (beforeClipState initial s) :=by
  have hH:=hL.hu
  have hU:=hL.uv
  have hV:=hL.vk
  constructor
  · simpa [beforeClipState,Function.update_apply] using hL.count
  · simp [beforeClipState,Function.update_apply]
    omega
  · simpa [beforeClipState,Function.update_apply] using hL.kw
  · simpa [beforeClipState,Function.update_apply] using hL.wx
  · simpa [beforeClipState,Function.update_apply] using hL.xy

end NLARootSeedReductionMachine
end
