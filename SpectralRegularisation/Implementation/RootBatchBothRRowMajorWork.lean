module

public import SpectralRegularisation.Implementation.RootBatchRightRRowMajorWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAToomStridedGather

def publishLeftRRowMajor : List Assignment := [.literal 183034 0,.add 183031 133023 183034]
def copyBothRRowMajor := sequenceProgram copyRightRRowMajor
  (sequenceProgram copyDenseRRowMajor (program publishLeftRRowMajor))

/-- Materialize both actual R banks once and retain their row-major bases for
all occupied groups. The right selection restores the left input pointer. -/
theorem both_r_to_row_major (a : MachineState) (pc : a.pc = 0) (n : ℕ)
    (count : a.indices 178100 = n)
    (rightLive : a.indices 178241+2*(n*n) ≤ a.indices 31)
    (leftLive : a.indices 178111+2*(n*n) ≤ a.indices 31) :
    ∃ t f, execute copyBothRRowMajor t a = some f ∧ Halted copyBothRRowMajor f ∧
      f.indices 133020 = n ∧ f.indices 183030 = a.indices 31+2*n ∧
      f.indices 183031 = a.indices 31+4*n+2*(n*n) ∧
      f.indices 31 = a.indices 31+4*n+4*(n*n) ∧
      (∀ left : Bool, f.indices (if left then 183031 else 183030)+2*(n*n) ≤ f.indices 31) ∧
      (∀ left : Bool, ∀ i<n, ∀ j<n,
        complexWord f.memory (f.indices (if left then 183031 else 183030)) (i*n+j) =
          complexWord a.memory (a.indices (if left then 178111 else 178241)) (j*n+i)) ∧
      (∀ x, x<a.indices 31 → f.memory x = a.memory x) ∧
      (∀ k, 3260 ≤ k → k ∉ [178111,133020,133023,183030,183031,183032,183033,183034] →
        f.indices k = a.indices k) ∧
      (∀ k, 1 ≤ k → f.registers k = a.registers k) ∧ t ≤ 140*(n+1)^2 := by
  obtain ⟨u,g,first,hg,_,rightPtr,rightTop,leftBank,_,rightWords,rightOld,rightIx,rightRegs,rightClock⟩ :=
    right_r_to_row_major a pc n count rightLive
  let g0 := {g with pc := 0}
  have dim : g0.indices 178100 = n := by
    apply (rightIx _ (by decide) (by decide) (by decide) (by decide) (by simp [rightRSourceSetup,rightRRowMajorPublish,destination])).trans count
  have live : g0.indices 178111+2*(n*n) ≤ g0.indices 31 := by
    change g.indices 178111+2*(n*n) ≤ g.indices 31
    rw [leftBank,rightTop]
    omega
  obtain ⟨v,h,second,hh,nWord,leftPtr,leftTop,leftWords,leftOld,leftIx,leftRegs,leftClock⟩ :=
    dense_r_to_row_major g0 rfl n dim live
  let h0 := {h with pc := 0}
  obtain ⟨publish,publishHalt,_⟩ := program_correct publishLeftRRowMajor h0 rfl
  let f := run publishLeftRRowMajor h0
  have fi (k : ℕ) (outside : k ∉ publishLeftRRowMajor.map destination) : f.indices k = h.indices k := by
    apply run_index_outside
    intro q member eq
    exact outside (List.mem_map.mpr ⟨q,member,eq.symm⟩)
  have memory : f.memory = h.memory := run_memory _ _
  have rightBase : f.indices 183030 = a.indices 31+2*n :=
    (fi _ (by simp [publishLeftRRowMajor,destination])).trans
      ((leftIx _ (by decide) (by decide) (by decide)).trans rightPtr)
  have leftBase : f.indices 183031 = a.indices 31+4*n+2*(n*n) := by
    simp only [f,h0,run,publishLeftRRowMajor,applyAssignment,destination,value]
    change h.indices 133023 = _
    rw [leftPtr]
    change g.indices 31+2*n = _
    rw [rightTop]
    omega
  have frontier : f.indices 31 = a.indices 31+4*n+4*(n*n) := by
    rw [fi 31 (by simp [publishLeftRRowMajor,destination]),leftTop]
    change g.indices 31+2*n+2*(n*n) = _
    rw [rightTop]
    omega
  have entryBound (i j : ℕ) (hi : i<n) (hj : j<n) : i*n+j+1 ≤ n*n := by
    have up := Nat.mul_le_mul_right n hi
    rw [Nat.succ_mul] at up
    omega
  have middle := execute_sequence _ _ _ _ _ _ _ second hh publish
  have total := execute_sequence _ _ _ _ _ _ _ first hg middle
  refine ⟨_,_,total,halted_sequence _ _ _ (halted_sequence _ _ _ publishHalt),
    (fi _ (by simp [publishLeftRRowMajor,destination])).trans nWord,rightBase,leftBase,frontier,?_,?_,?_,?_,?_,?_⟩
  · intro left
    cases left
    · change f.indices 183030+2*(n*n) ≤ f.indices 31
      rw [rightBase,frontier]; omega
    · change f.indices 183031+2*(n*n) ≤ f.indices 31
      rw [leftBase,frontier]; omega
  · intro left i hi j hj
    cases left
    · change complexWord f.memory (f.indices 183030) (i*n+j) = _
      rw [memory,rightBase,←rightPtr]
      have same : complexWord h.memory (g.indices 183030) (i*n+j) = complexWord g.memory (g.indices 183030) (i*n+j) :=
        NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ leftOld
          (by change g.indices 183030+2*(i*n+j)+2 ≤ g.indices 31; rw [rightPtr,rightTop]; nlinarith only [entryBound i j hi hj])
      exact same.trans (rightWords i hi j hj)
    · change complexWord f.memory (f.indices 183031) (i*n+j) = _
      rw [memory,leftBase]
      have ptr : h.indices 133023 = a.indices 31+4*n+2*(n*n) := by
        change h.indices 133023 = _
        rw [leftPtr];change g.indices 31+2*n = _;rw [rightTop];omega
      rw [←ptr,leftWords i hi j hj]
      change complexWord g.memory (g.indices 178111) (j*n+i) = _
      rw [leftBank]
      exact NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ rightOld
        (by nlinarith only [leftLive,entryBound j i hj hi])
  · intro x hx
    exact (congrFun memory x).trans ((leftOld x (by change x<g.indices 31; rw [rightTop]; omega)).trans (rightOld x hx))
  · intro k high outside
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
    apply (fi k (by simp [publishLeftRRowMajor,destination]; tauto)).trans
      ((leftIx k high (by tauto) (by tauto)).trans ?_)
    apply rightIx k high (by tauto) (by tauto) (by tauto)
    simp [rightRSourceSetup,rightRRowMajorPublish,destination]
    tauto
  · intro k high
    exact (congrFun (run_reals publishLeftRRowMajor h0) k).trans ((leftRegs k high).trans (rightRegs k high))
  · change u+1+(v+1+2) ≤ _
    nlinarith only [rightClock,leftClock,Nat.zero_le n,Nat.zero_le (n^2)]

end NLARootBatch.TriangularPreparation
end


