module

public import SpectralRegularisation.Implementation.RootStoredColumnDivisionSettersWork
public import SpectralRegularisation.Implementation.RootStoredColumnDivisionCacheWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootStoredColumnDivision
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem setter_stage {r c src fac : ℕ} {o s : MachineState} (xs : List Assignment)
    (hx : xs ∈ [rowAssignments,transposeAssignments,restoreAssignments])
    (hc : Cache r c src fac o s) (hf : Frame r c o s) :
    let t:=run xs {s with pc:=0}
    execute (NLANaturalIndexCode.program xs) xs.length {s with pc:=0}=some t ∧
      Halted (NLANaturalIndexCode.program xs) t ∧ Cache r c src fac o t ∧
      Frame r c o t ∧ t.memory=s.memory := by
  let s0 : MachineState := {s with pc:=0}
  let t:=run xs s0
  have he:=NLANaturalIndexCode.program_correct xs s0 rfl
  have hm : t.memory=s.memory := run_memory _ s0
  have hr : t.registers=s.registers := run_reals _ s0
  refine ⟨he.1,he.2.1,?_,?_,hm⟩
  · exact cache_transfer hc (fun i h=>setter_keep xs hx s0 i (by unfold Protected at h; omega)
      (Or.inr (by unfold Protected at h; omega)))
  · exact frame_extend hf (fun i _=>congrFun hm i) (fun i h=>setter_keep xs hx s0 i h.1 h.2.1)
      (fun i _=>congrFun hr i)

theorem result_output_pc {r c src fac : ℕ} {o t : MachineState}
    (h : Result r c src fac o t) (pc : ℕ) : Result r c src fac o {t with pc:=pc} :=
  ⟨h.output_pointer,h.temporary_pointer,h.end_pointer,h.frontier,h.words,h.dimension,
   h.right_rank,h.left_rank,h.bits,h.metadata,h.indices,h.reals,h.memory,by exact {h.inputs with}⟩

end NLARootStoredColumnDivision
end
