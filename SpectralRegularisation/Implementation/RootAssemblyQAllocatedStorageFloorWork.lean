module

public import SpectralRegularisation.Implementation.RootAssemblyQPairStorageFloorWork
public import SpectralRegularisation.Implementation.RootAssemblyQAllocatedRecordsWork
public import SpectralRegularisation.Implementation.RootBatchCompleteDescriptorArenasWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.FinalQ
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLARootBatch.Packed NLAToomStridedGather NLARootBatch.TriangularPreparation


theorem allocated_final_q_records_with_floor (a:MachineState) (pc:a.pc=0) (n L:ℕ) (n1:1≤n) (L1:1≤L)
    (budget:Nat.clog 2 (2*n)≤L) (dim:a.indices 180000=n)
    (live:∀ side,a.indices (qPort side)+2*(n*n)≤a.indices 31)
    (unit:∀ side,∀ i<n,∀ j<n,‖plainQ a side n i j‖≤1) :
    ∃ (t:ℕ) (f:MachineState) (q:Bool→ℕ→ℕ) (mat:Bool→ℕ→ℕ→ℂ),
      execute allocateAndPackQ t a=some f ∧ Halted allocateAndPackQ f ∧ t≤25000*n^2*L+9 ∧
      (∀ side,FinalQRecord n (finalBits n) (tailAddress side f) (f.indices 31) f.memory (q side)
        (fun p i j=>complexPlane p (mat side i j))) ∧
      (∀ side,∀ i<n,∀ j<n,mat side i j=plainQ a side n i j) ∧
      (∀ side,∀ k,7≤k → q side k=0) ∧
      f.indices 183040=a.indices 31 ∧ f.indices 183041=a.indices 31+21*(a.indices 180012+1) ∧
      f.indices 31=a.indices 31+42*(a.indices 180012+1)+8*(n*n)+12*n ∧
      (∀ y,y<a.indices 31 → f.memory y=a.memory y) ∧
      (∀ k,k∈persistentPorts → k≠183040 → k≠183041 → f.indices k=a.indices k) ∧
      ∀ side p:Bool,a.indices 31+42*(a.indices 180012+1)≤q side (if p then 4 else 3) ∧
        a.indices 31+42*(a.indices 180012+1)≤q side (if p then 6 else 5) := by
  obtain ⟨ex,hh,right,left,top,mem,_,ix⟩:=allocate_two_complete_descriptor_arenas a pc
  let c:MachineState:={run allocateTwoCompleteDescriptorArenas a with pc:=0}
  have ci(k:ℕ)(hk:k∈persistentPorts)(nr:k≠183040)(nl:k≠183041):c.indices k=a.indices k:=by
    apply ix
    have all:∀ j∈persistentPorts,j≠183040 → j≠183041 → j∉allocateTwoCompleteDescriptorArenas.map destination:=by decide +kernel
    exact all k hk nr nl
  have ptr(side:Bool):c.indices (qPort side)=a.indices (qPort side):=ci _ (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> decide)
  have count:c.indices 180012=a.indices 180012:=ci _ (by decide) (by decide) (by decide)
  have same(side:Bool)(i j:ℕ):plainQ c side n i j=plainQ a side n i j:=by
    unfold plainQ;rw [ptr];change complexWord (run allocateTwoCompleteDescriptorArenas a).memory _ _=_;rw [mem]
  have rt:tailAddress false c=a.indices 31+21*a.indices 180012:=by
    change c.indices 183040+21*c.indices 180012=_
    rw [count];exact congrArg (fun x=>x+21*a.indices 180012) right
  have lt:tailAddress true c=a.indices 31+21*(a.indices 180012+1)+21*a.indices 180012:=by
    change c.indices 183041+21*c.indices 180012=_
    rw [count];exact congrArg (fun x=>x+21*a.indices 180012) left
  have ct:c.indices 31=a.indices 31+42*(a.indices 180012+1):=top
  obtain ⟨v,g,q,mat,runG,hg,price,rec,entries,unused,heap,preserved,ports,storage⟩:=
    both_final_q_records_with_floor c rfl n L n1 L1 budget ((ci _ (by decide) (by decide) (by decide)).trans dim)
      (fun side=>by rw [ptr,rt];have :=live side;omega) (by rw [rt,lt];omega) (by rw [lt,ct];omega)
      (fun side i hi j hj=>by rw [same];exact unit side i hi j hj)
  have addr(side:Bool):tailAddress side g=tailAddress side c:=by
    change g.indices _+21*g.indices _=c.indices _+21*c.indices _
    rw [ports (descriptorArenaPort side) (by cases side <;> decide),ports 180012 (by decide)]
  refine ⟨_,_,q,mat,execute_sequence _ _ _ _ _ _ _ ex hh runG,halted_sequence _ _ _ hg,by omega,?_,?_,unused,
    (ports 183040 (by decide)).trans right,(ports 183041 (by decide)).trans left,heap.trans (by rw [ct]),?_,?_,?_⟩
  · intro side;change FinalQRecord _ _ (tailAddress side g) _ _ _ _;rw [addr];exact rec side
  · intro side i hi j hj;exact (entries side i hi j hj).trans (same side i j)
  · intro y hy;apply (preserved y (by rw [ct];omega) ?_).trans (congrFun mem y)
    intro side;cases side <;> apply Or.inl
    · rw [rt];omega
    · rw [lt];omega
  · intro k hk nr nl;exact (ports k hk).trans (ci k hk nr nl)
  · intro side p;rw [←ct];exact storage side p
end NLARootBatch.FinalQ
end
