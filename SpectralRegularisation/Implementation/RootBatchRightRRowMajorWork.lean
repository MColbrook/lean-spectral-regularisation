module

public import SpectralRegularisation.Implementation.RootBatchDenseRRowMajorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLAToomStridedGather

def rightRSourceSetup : List Assignment := [
  .literal 183033 0,.add 183032 178111 183033,.add 178111 178241 183033]
def rightRRowMajorPublish : List Assignment := [
  .literal 183034 0,.add 183030 133023 183034,.add 178111 183032 183034]
def copyRightRRowMajor := sequenceProgram (program rightRSourceSetup)
  (sequenceProgram copyDenseRRowMajor (program rightRRowMajorPublish))

/-- The right orientation has its own persistent R bank. Temporarily select
that bank for the existing transpose and restore the left R pointer afterwards. -/
theorem right_r_to_row_major (a : MachineState) (pc : a.pc = 0) (n : ℕ)
    (count : a.indices 178100 = n) (live : a.indices 178241+2*(n*n) ≤ a.indices 31) :
    ∃ t f, execute copyRightRRowMajor t a = some f ∧ Halted copyRightRRowMajor f ∧
      f.indices 133020 = n ∧ f.indices 183030 = a.indices 31+2*n ∧
      f.indices 31 = a.indices 31+2*n+2*(n*n) ∧
      f.indices 178111 = a.indices 178111 ∧ f.indices 178241 = a.indices 178241 ∧
      (∀ i<n, ∀ j<n, complexWord f.memory (f.indices 183030) (i*n+j) =
        complexWord a.memory (a.indices 178241) (j*n+i)) ∧
      (∀ x, x<a.indices 31 → f.memory x = a.memory x) ∧
      (∀ k, 3260 ≤ k → k ≠ 178111 → k ≠ 133020 → k ≠ 133023 →
        k ∉ (rightRSourceSetup++rightRRowMajorPublish).map destination → f.indices k = a.indices k) ∧
      (∀ k, 1 ≤ k → f.registers k = a.registers k) ∧ t ≤ 72*(n+1)^2 := by
  obtain ⟨setup,setupHalt,_⟩ := program_correct rightRSourceSetup a pc
  let c := {run rightRSourceSetup a with pc := 0}
  have cfg : c.indices 178111 = a.indices 178241 ∧ c.indices 183032 = a.indices 178111 ∧
      c.indices 178100 = n ∧ c.indices 31 = a.indices 31 := by
    simp [c,run,rightRSourceSetup,applyAssignment,destination,value,count]
  have cmem : c.memory = a.memory := run_memory _ _
  obtain ⟨u,g,go,hg,dim,ptr,top,words,old,ix,regs,clock⟩ := dense_r_to_row_major c rfl n cfg.2.2.1
    (by rw [cfg.1,cfg.2.2.2]; exact live)
  let g0 := {g with pc := 0}
  obtain ⟨publish,publishHalt,_⟩ := program_correct rightRRowMajorPublish g0 rfl
  let f := run rightRRowMajorPublish g0
  have saved : g.indices 183032 = a.indices 178111 := (ix _ (by decide) (by decide) (by decide)).trans cfg.2.1
  have ports : f.indices 183030 = a.indices 31+2*n ∧ f.indices 178111 = a.indices 178111 := by
    simp [f,g0,run,rightRRowMajorPublish,applyAssignment,destination,value,ptr,cfg.2.2.2,saved]
  have fi (k : ℕ) (outside : k ∉ rightRRowMajorPublish.map destination) : f.indices k = g.indices k := by
    apply run_index_outside
    intro q member eq
    exact outside (List.mem_map.mpr ⟨q,member,eq.symm⟩)
  have fmem : f.memory = g.memory := run_memory _ _
  have middle := execute_sequence _ _ _ _ _ _ _ go hg publish
  have total := execute_sequence _ _ _ _ _ _ _ setup setupHalt middle
  refine ⟨_,_,total,halted_sequence _ _ _ (halted_sequence _ _ _ publishHalt),?_,ports.1,?_,ports.2,?_,?_,?_,?_,?_,?_⟩
  · exact (fi 133020 (by simp [rightRRowMajorPublish,destination])).trans dim
  · exact (fi 31 (by simp [rightRRowMajorPublish,destination])).trans (by simpa only [cfg.2.2.2] using top)
  · change f.indices 178241 = a.indices 178241
    apply (fi 178241 (by simp [rightRRowMajorPublish,destination])).trans
    apply (ix _ (by decide) (by decide) (by decide)).trans
    simp [c,run,rightRSourceSetup,applyAssignment,destination,value]
  · intro i hi j hj
    change complexWord f.memory (f.indices 183030) (i*n+j) = _
    rw [fmem,ports.1,←cfg.2.2.2,←ptr]
    exact (words i hi j hj).trans (by rw [cmem,cfg.1])
  · intro x hx
    exact (congrFun fmem x).trans ((old x (by rw [cfg.2.2.2]; exact hx)).trans (congrFun cmem x))
  · intro k high notR notN notPtr outside
    have both : k ∉ rightRSourceSetup.map destination ∧ k ∉ rightRRowMajorPublish.map destination := by
      simpa only [List.map_append,List.mem_append,not_or] using outside
    have left := both.1
    have right := both.2
    apply (fi k right).trans ((ix k high notN notPtr).trans ?_)
    change (run rightRSourceSetup a).indices k = a.indices k
    apply run_index_outside
    intro q member eq
    exact left (List.mem_map.mpr ⟨q,member,eq.symm⟩)
  · intro k high
    exact (congrFun (run_reals rightRRowMajorPublish g0) k).trans
      ((regs k high).trans (congrFun (run_reals rightRSourceSetup a) k))
  · change 3+1+(u+1+3) ≤ _
    nlinarith only [clock,Nat.zero_le n,Nat.zero_le (n^2)]

end NLARootBatch.TriangularPreparation
end

