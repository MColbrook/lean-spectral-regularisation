module

public import SpectralRegularisation.Implementation.RootBatchAllocatedTargetLayoutWork
public import SpectralRegularisation.Implementation.RootBatchOriginalQRPanelWork
public import SpectralRegularisation.Implementation.RootBatchPartitionClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient
def initializedQRRow (left : Bool):=sequenceProgram allocateTargetSum (produceSelectedRow left)

/-- All data are specified in terms of the original memory image and
the explicitly calculated zero-fill layout. No intermediate execution
or equality of a packed product with an arbitrary vector is a premise. -/
theorem initialized_qr_row (a : MachineState) (pc : a.pc=0) (N count b : ℕ) (N2 : 2≤N)
    (dim : a.indices 0=N) (cnt : a.indices 133002=count) (left : Bool) (gs : ℕ→SelectedGroup) (q : ℕ→ℕ→ℕ)
    (qb : ℕ→ℕ) (basis : Bool→ℕ→ℕ→ℝ) (precision : Fin N→ℕ) (coordinates : Fin N→ℂ)
    (original : Fin N→EuclideanSpace ℂ (Fin N)) (R : Matrix (Fin N) (Fin N) ℂ)
    (book : FrozenTargetGroups (allocatedTarget a) N count left gs q)
    (record : (allocatedTarget a).indices 133001+21*count+21≤a.indices 31)
    (natural : ∀ x∈groupNaturalFields,(allocatedTarget a).memory ((allocatedTarget a).indices 133001+21*count+x.1)=(qb x.1:ℝ))
    (table : PendingThin (storedScene (groupAt (allocatedTarget a) count) qb) N b N N basis)
    (cols : ∀ p,(storedScene (groupAt (allocatedTarget a) count) qb).indices (columnPort p)+N≤a.indices 31)
    (bias : ∀ p,(storedScene (groupAt (allocatedTarget a) count) qb).indices (biasPort p)+N≤a.indices 31)
    (part : GroupPartition (allocatedTarget a) left N count gs q R coordinates)
    (occupied : ∀ j : Fin count,1≤(gs j.val).size) (budget : ∀ i,(2*N)^4≤2^(precision i))
    (bound : ∀ i,‖coordinates i‖≤2*groupScale (precision i))
    (columns : ∀ i,‖mixedQRColumn basis R i-original i‖≤1/(groupScale (precision i))^8)
    (normed : ‖∑ i,coordinates i • original i‖≤2)
    (well : (3/4:ℝ)*‖triangularCoordinates (allocatedTarget a) left N count gs q‖≤‖representedTarget (allocatedTarget a) left N count gs q basis‖)
    (panel : directionSlot (allocatedTarget a) left+2*N≤a.indices 31) :
    ∃ t f,execute (initializedQRRow left) t a=some f ∧ Halted (initializedQRRow left) f ∧
      t≤groupClockPrefix gs q (a.indices 143000) count+(groupNaturalFields.map (fieldClock qb)).sum+basisProductCost N b+20*N+101 ∧
      ‖storedSelectedRow f (directionSlot (allocatedTarget a) left) N-(∑ i,coordinates i • original i)‖≤1/(10000*(N:ℝ)^4) ∧
      ‖storedSelectedRow f (directionSlot (allocatedTarget a) left) N-(∑ i,coordinates i • original i)‖<((N:ℝ)^3)⁻¹ ∧
      (∀ x,x<a.indices 31 → (x<directionSlot (allocatedTarget a) left ∨ directionSlot (allocatedTarget a) left+2*N≤x) → f.memory x=a.memory x) ∧
      f.indices 31=a.indices 31+12*N :=by
  obtain ⟨g,setup,hg,eq⟩:=allocate_target_exact a pc
  obtain ⟨z,one,n,sum,front,num,rank⟩:=allocated_target_layout a
  obtain ⟨u,f,compute,hf,time,err,fine,keep,_,top⟩:=produce_original_qr_row (allocatedTarget a) rfl N count b N2
    (part.count_of_occupied occupied) left gs q book z (num.trans cnt) one qb basis (sum ▸ record) natural table
    (fun p=>sum ▸ cols p) (fun p=>sum ▸ bias p) precision coordinates original R part
    (fun i hi=>allocated_target_zero a i (dim ▸ hi)) budget bound columns normed well (n.trans dim) (sum ▸ panel)
  rw [←eq] at compute
  have total:=execute_sequence _ _ _ _ _ _ _ setup hg compute
  refine ⟨_,_,total,halted_sequence _ _ _ hf,?_,err,fine,?_,?_⟩
  · rw [rank] at time;rw [dim];omega
  · intro x hx outside;exact (keep x (sum ▸ hx) outside).trans (allocated_target_prefix a x hx)
  · change f.indices 31=_;rw [top,front,dim];omega
end NLARootBatch.Packed
end
