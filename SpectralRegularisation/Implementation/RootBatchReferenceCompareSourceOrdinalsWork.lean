module

public import SpectralRegularisation.Implementation.RootBatchReferenceFirstCellGuardWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation

def compareSourceOrdinals : Program := [
  .indexBranchLT 190570 185241 2 1,
  .indexBranchLT 185241 190570 2 3,
  .indexLiteral 190571 0 4,.indexLiteral 190571 1 4,.halt]

theorem compare_source_ordinals (a:MachineState) (pc:a.pc=0):
    ∃ t f,execute compareSourceOrdinals t a=some f ∧ Halted compareSourceOrdinals f ∧ t≤3 ∧
      (f.indices 190571=1 ↔ a.indices 190570=a.indices 185241) ∧
      (f.indices 190571=0 ∨ f.indices 190571=1) ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ j,j≠190571 → f.indices j=a.indices j:=by
  let out (bit:ℕ):MachineState:={a with pc:=4,indices:=Function.update a.indices 190571 bit}
  have run:∃ t b,execute compareSourceOrdinals t a=some (out b) ∧ t≤3 ∧
      (b=1 ↔ a.indices 190570=a.indices 185241) ∧ (b=0 ∨ b=1):=by
    by_cases lt:a.indices 190570<a.indices 185241
    · refine ⟨2,0,?_,by decide,by simp [ne_of_lt lt],by simp⟩
      simp [compareSourceOrdinals,execute,step,pc,lt,out]
    · by_cases gt:a.indices 185241<a.indices 190570
      · refine ⟨3,0,?_,by decide,by simp [ne_of_gt gt],by simp⟩
        simp [compareSourceOrdinals,execute,step,pc,lt,gt,out]
      · have eq:a.indices 190570=a.indices 185241:=by omega
        refine ⟨3,1,?_,le_rfl,by simp [eq],by simp⟩
        simp [compareSourceOrdinals,execute,step,pc,lt,gt,out]
  obtain ⟨t,b,ex,cap,valid,bin⟩:=run
  exact ⟨_,_,ex,rfl,cap,by simpa [out] using valid,by simpa [out] using bin,rfl,rfl,
    fun j ne=>by simp [out,Function.update_apply,ne]⟩
end NLARootBatch.MomentGeometry
end
