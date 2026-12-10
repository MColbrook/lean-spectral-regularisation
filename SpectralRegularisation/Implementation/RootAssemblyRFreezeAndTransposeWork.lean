module

public import SpectralRegularisation.Implementation.RootBatchBothRRowMajorWork
public import SpectralRegularisation.Implementation.RootBatchDescriptorFloorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAToomStridedGather

def routeObservedR : List Assignment := freezeDescriptorFloor ++ [.add 178100 180000 183042]
def prepareObservedR := sequenceProgram (program routeObservedR) copyBothRRowMajor

/-- Freeze the post-Q frontier, load the observed order and materialize both unscaled R matrices. -/
theorem prepare_observed_r (a : MachineState) (pc : a.pc = 0) (n : ℕ)
    (dimension : a.indices 180000 = n)
    (rightLive : a.indices 178241+2*(n*n) ≤ a.indices 31)
    (leftLive : a.indices 178111+2*(n*n) ≤ a.indices 31) :
    ∃ t f, execute prepareObservedR t a = some f ∧ Halted prepareObservedR f ∧
      f.indices 133020 = n ∧ f.indices 183049 = a.indices 31 ∧
      f.indices 183030 = a.indices 31+2*n ∧ f.indices 183031 = a.indices 31+4*n+2*(n*n) ∧
      f.indices 31 = a.indices 31+4*n+4*(n*n) ∧
      (∀ left : Bool, f.indices (if left then 183031 else 183030)+2*(n*n) ≤ f.indices 31) ∧
      (∀ left : Bool, ∀ i<n, ∀ j<n, complexWord f.memory
        (f.indices (if left then 183031 else 183030)) (i*n+j) =
        complexWord a.memory (a.indices (if left then 178111 else 178241)) (j*n+i)) ∧
      (∀ y, y<a.indices 31 → f.memory y=a.memory y) ∧
      (∀ k,3260≤k → k ∉ [178100,178111,133020,133023,183030,183031,183032,183033,183034,183042,183049] →
        f.indices k=a.indices k) ∧ t ≤ 140*(n+1)^2+4 := by
  obtain ⟨setup,endSetup,_⟩ := program_correct routeObservedR a pc
  let c := run routeObservedR a
  let d : MachineState := {c with pc:=0}
  have unchanged (k : ℕ) (outside : k ∉ [178100,183042,183049]) : d.indices k=a.indices k := by
    change (run routeObservedR a).indices k = a.indices k
    apply run_index_outside
    intro v hv
    simp only [routeObservedR,freezeDescriptorFloor,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simp_all [destination]
  have dim : d.indices 178100=n := by
    simpa [d,c,routeObservedR,freezeDescriptorFloor,run,applyAssignment,destination,value] using dimension
  have floor : d.indices 183049=a.indices 31 := by
    simp [d,c,routeObservedR,freezeDescriptorFloor,run,applyAssignment,destination,value]
  have front := unchanged 31 (by decide)
  have memory : d.memory=a.memory := run_memory _ _
  obtain ⟨u,f,copy,halt,nword,r,l,top,spans,words,old,keep,time⟩ :=
    both_r_to_row_major d rfl n dim
      (by rw [unchanged 178241 (by decide),front]; exact rightLive)
      (by rw [unchanged 178111 (by decide),front]; exact leftLive)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ setup endSetup copy,halted_sequence _ _ _ halt,nword,
    (keep _ (by decide) (by decide)).trans floor, r.trans (by rw [front]), l.trans (by rw [front]),
    top.trans (by rw [front]),spans,?_,?_,?_,?_⟩
  · intro side i hi j hj
    exact (words side i hi j hj).trans (by rw [memory,unchanged _ (by cases side <;> decide)])
  · intro y hy
    exact (old y (by rwa [front])).trans (congrFun memory y)
  · intro k high outside
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
    exact (keep k high (by simp_all)).trans (unchanged k (by simp_all))
  · change 3+1+u ≤ _
    omega
end NLARootBatch.TriangularPreparation
end
