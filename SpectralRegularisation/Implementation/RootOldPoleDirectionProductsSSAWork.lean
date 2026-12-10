module

public import SpectralRegularisation.Implementation.RootOldPoleDirectionProductsStateWork

@[expose] public section

/-! Executed ordinary save and setter stages with opaque cache/frame
transport. Source arrays and their successful executions are not premises. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleDirectionProductsSSA
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootOldPoleDirectionProductsProgram NLARootOldPoleDirectionProductsCache
  NLARootOldPoleDirectionProductsState

theorem save_correct (initial : MachineState) (hp : initial.pc=0) :
    ∃ final,execute (program saveAssignments) 37 {initial with pc:=0}=some final ∧
      Halted (program saveAssignments) final ∧ Cache initial final ∧
      Frame (initial.indices 31) (initial.indices 31+2*(initial.indices 0*initial.indices 0)+4*initial.indices 0)
        initial final ∧ final.memory=initial.memory ∧
      NLAOrdinaryRectangularTransposeData.Inputs (initial.indices 0) (initial.indices 0)
        (initial.indices 91089) (initial.indices 31) {final with pc:=0} := by
  have hSame : {initial with pc:=0}=initial := by cases initial;simp_all
  have he:=program_correct saveAssignments initial hp
  have hf:=ssa_frame (initial.indices 31) (initial.indices 31+2*(initial.indices 0*initial.indices 0)+4*initial.indices 0)
    saveAssignments initial (by simp)
  rcases first_transpose_values initial with ⟨hr,hc,hs,ho⟩
  refine ⟨run saveAssignments initial,?_,he.2.1,save_cache initial,hf,run_memory _ _,⟨hr,hc,hs,ho⟩⟩
  simpa only [hSame,assignment_lengths.1] using he.1

theorem setter_correct (original initial : MachineState) (args : List Assignment)
    (hArgs : args ∈ [uAssignments,rowAssignments,restoreAssignments]) (hCache : Cache original initial) :
    ∃ final,execute (program args) args.length {initial with pc:=0}=some final ∧
      Halted (program args) final ∧ Cache original final ∧
      Frame (original.indices 31) (original.indices 31+2*(original.indices 0*original.indices 0)+4*original.indices 0)
        initial final ∧ final.memory=initial.memory ∧ final=run args {initial with pc:=0} := by
  let final:=run args {initial with pc:=0}
  have he:=program_correct args {initial with pc:=0} rfl
  have hc : Cache original {initial with pc:=0}:=hCache.transfer (fun _ _ => rfl)
  have hf:=ssa_frame (original.indices 31) (original.indices 31+2*(original.indices 0*original.indices 0)+4*original.indices 0)
    args {initial with pc:=0} (List.mem_cons_of_mem saveAssignments hArgs)
  refine ⟨final,he.1,he.2.1,hc.transfer (setters_preserve args hArgs _),?_,run_memory _ _,rfl⟩
  exact ⟨hf.memory,hf.indices,hf.reals⟩

end NLARootOldPoleDirectionProductsSSA
end
