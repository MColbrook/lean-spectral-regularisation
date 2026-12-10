module

public import SpectralRegularisation.Implementation.RootBatchPendingUpdateWork

@[expose] public section

/-! Reserve all k pending record locations in constant charged time. The
frontier jump writes only address registers and no RAM. Every subsequent
record fits between the old and new frontiers. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log
open DeterministicSpectralRegularisation NLANaturalIndexCode

def reserveAssignments : List Assignment := [
  .literal 130809 0,.literal 130812 2,.literal 130813 6,.add 130800 0 130809,.add 130801 31 130809,
  .literal 130802 0,.mul 130816 130813 130800,.add 130817 130816 130812,.mul 130818 130817 107710,
  .add 31 130801 130818]

theorem reserve_records (a : MachineState) (pc : a.pc=0) :
    ∃ b,execute (program reserveAssignments) 10 a=some b ∧ Halted (program reserveAssignments) b ∧
      b.indices 130800=a.indices 0 ∧ b.indices 130801=a.indices 31 ∧ b.indices 130802=0 ∧
      b.indices 31=recordBase (a.indices 0) (a.indices 31) (a.indices 107710) ∧ b.memory=a.memory ∧ b.registers=a.registers ∧
      (∀ j,j<a.indices 107710 → recordBase (a.indices 0) (a.indices 31) j+6*a.indices 0+2≤b.indices 31) ∧
      (∀ i,i≠31→(i<130800 ∨ 130819 ≤ i)→b.indices i=a.indices i) := by
  obtain ⟨ex,ht,_⟩:=NLANaturalIndexCode.program_correct reserveAssignments a pc
  let b:=run reserveAssignments a
  have dims : b.indices 130800=a.indices 0 ∧ b.indices 130801=a.indices 31 ∧ b.indices 130802=0 ∧
      b.indices 31=recordBase (a.indices 0) (a.indices 31) (a.indices 107710):=by
    simp [b,reserveAssignments,run,applyAssignment,value,destination,recordBase]
  refine ⟨b,ex,ht,dims.1,dims.2.1,dims.2.2.1,dims.2.2.2,run_memory _ _,run_reals _ _,?_,?_⟩
  · intro j hj
    have h:=Nat.mul_le_mul_left (6*a.indices 0+2) (show j+1≤a.indices 107710 by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    rw [dims.2.2.2];unfold recordBase;omega
  · intro i notF bound
    apply run_index_outside
    intro q h
    have all : reserveAssignments.all (fun x=>decide
      (destination x=31 ∨ 130800≤destination x ∧ destination x<130819))=true:=by decide +kernel
    have ad:=of_decide_eq_true ((List.all_eq_true.mp all) q h);omega

end NLARootBatch.Log
end
