module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAllocatedStateWork

@[expose] public section

/-! Executed ordinary setup/restore programs with opaque cache/frame transfer.
No later state or execution trace is supplied to either endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationAllocatedSSA
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootSeedColumnNormalizationAllocatedProgram NLARootSeedColumnNormalizationAllocatedCache
  NLARootSeedColumnNormalizationAllocatedState

theorem setter_correct (n front : ℕ) (original initial : MachineState) (args : List Assignment)
    (hArgs : args  ∈  [yTransposeAssignments,yCopyAssignments,rowsAssignments,xTransposeAssignments,restoreAssignments])
    (hCache : Cache original initial) (hStorage : Storage n front initial) :
    ∃ final,execute (program args) args.length {initial with pc:=0}=some final ∧
      Halted (program args) final ∧ Cache original final ∧ Storage n front final ∧
      Frame front (front+8*(n*n)+2*n) initial final ∧ final.memory=initial.memory ∧
      final=run args {initial with pc:=0} := by
  let final:=run args {initial with pc:=0}
  have he:=program_correct args {initial with pc:=0} rfl
  have hCR : Cache original {initial with pc:=0}:=hCache.transfer (fun _ _ => rfl)
  have hSR : Storage n front {initial with pc:=0}:=hStorage.transfer (fun _ _ => rfl)
  have hp:=setters_protected args hArgs {initial with pc:=0}
  have hf:=ssa_frame front (front+8*(n*n)+2*n) args {initial with pc:=0}
    (List.mem_cons_of_mem saveAssignments hArgs)
  refine ⟨final,he.1,he.2.1,hCR.transfer hp,hSR.transfer hp,?_,?_,rfl⟩
  · exact ⟨hf.memory,hf.indices,hf.reals⟩
  · exact run_memory args {initial with pc:=0}

theorem save_correct (n front : ℕ) (initial : MachineState) (hp : initial.pc=0)
    (hn : initial.indices 0=n) (hb : initial.indices 31=front) :
    ∃ final,execute (program saveAssignments) 39 {initial with pc:=0}=some final ∧
      Halted (program saveAssignments) final ∧ Cache initial final ∧ Storage n front final ∧
      Frame front (front+8*(n*n)+2*n) initial final ∧ final.memory=initial.memory ∧
      NLAOrdinaryRectangularTransposeData.Inputs n n (initial.indices 91084) front {final with pc:=0} := by
  let final:=run saveAssignments initial
  have hSame : {initial with pc:=0}=initial := by cases initial;simp_all
  have he:=program_correct saveAssignments initial hp
  have hLen : saveAssignments.length=39:=assignment_lengths.1
  have hCache:=save_cache initial
  have hStorage:=save_storage initial n front hn hb
  have hFrame:=ssa_frame front (front+8*(n*n)+2*n) saveAssignments initial (by simp)
  rcases first_transpose_values initial n front hn hb with ⟨hR,hC,hS,hO⟩
  refine ⟨final,?_,he.2.1,hCache,hStorage,hFrame,run_memory saveAssignments initial,?_⟩
  · simpa only [hSame,hLen] using he.1
  · exact ⟨hR,hC,hS,hO⟩

end NLARootSeedColumnNormalizationAllocatedSSA
end
