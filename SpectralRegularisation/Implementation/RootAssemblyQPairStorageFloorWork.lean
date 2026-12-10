module

public import SpectralRegularisation.Implementation.RootAssemblyQPairRecordsWork
public import SpectralRegularisation.Implementation.RootAssemblyQRecordTransportWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.FinalQ
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed
  NLAToomStridedGather NLARootBatch.TriangularPreparation


/-- Publish the two Q descriptors before the query accumulator is allocated. The right
descriptor and its fresh planes survive the later left descriptor write. -/
theorem both_final_q_records_with_floor (a:MachineState) (pc:a.pc=0) (n L:ℕ) (n1:1≤n) (L1:1≤L)
    (budget:Nat.clog 2 (2*n)≤L) (dim:a.indices 180000=n)
    (qr:∀ side,a.indices (qPort side)+2*(n*n)≤tailAddress false a)
    (rightBefore:tailAddress false a+21≤tailAddress true a)
    (room:tailAddress true a+21≤a.indices 31)
    (unit:∀ side,∀ i<n,∀ j<n,‖plainQ a side n i j‖≤1) :
    ∃ (t:ℕ) (f:MachineState) (q:Bool→ℕ→ℕ) (mat:Bool→ℕ→ℕ→ℂ),
      execute bothFinalQ t a=some f ∧ Halted bothFinalQ f ∧ t≤25000*n^2*L ∧
      (∀ side,FinalQRecord n (finalBits n) (tailAddress side a) (f.indices 31) f.memory (q side)
        (fun p i j=>complexPlane p (mat side i j))) ∧
      (∀ side,∀ i<n,∀ j<n,mat side i j=plainQ a side n i j) ∧
      (∀ side,∀ k,7≤k → q side k=0) ∧ f.indices 31=a.indices 31+8*(n*n)+12*n ∧
      (∀ x,x<a.indices 31 → (∀ side,x<tailAddress side a ∨ tailAddress side a+21≤x) → f.memory x=a.memory x) ∧
      (∀ k,k∈persistentPorts → f.indices k=a.indices k) ∧
      ∀ side p:Bool,a.indices 31≤q side (if p then 4 else 3) ∧ a.indices 31≤q side (if p then 6 else 5) := by
  have live(side:Bool):a.indices (qPort side)+2*(n*n)≤a.indices 31:=by have :=qr side;omega
  obtain ⟨u,g,qR,first,hg,timeR,rR,fresh,emptyR,heap,old,keep⟩:=
    build_final_q_record false a pc n n1 dim (live false) (by omega) (unit false)
  let c:MachineState:={g with pc:=0}
  have sameAddr(side:Bool):tailAddress side c=tailAddress side a:=by
    have position:=keep (descriptorArenaPort side) (by cases side <;> decide)
    have count:=keep 180012 (by decide)
    change g.indices _+21*g.indices _=_
    rw [position,count];rfl
  have leftQ:c.indices (qPort true)=a.indices (qPort true):=keep _ (by decide)
  have ctop:c.indices 31=g.indices 31:=rfl
  have cm(i:ℕ)(hi:i<n)(j:ℕ)(hj:j<n):plainQ c true n i j=plainQ a true n i j:=by
    have h:=Nat.mul_le_mul_right n hj
    rw [Nat.succ_mul] at h
    have addr:=qr true
    have b:a.indices (qPort true)+2*(j*n+i)+2≤tailAddress false a:=by omega
    unfold plainQ
    rw [leftQ]
    apply NLALocalIterationMixedMomentGeometry.complex_prefix a.memory c.memory (tailAddress false a) (a.indices (qPort true)) (j*n+i) _ b
    intro x hx
    exact old x (by omega) (Or.inl hx)
  obtain ⟨v,h,qL,second,hh,timeL,rL,freshL,emptyL,heap2,old2,keep2⟩:=build_final_q_record true c rfl n n1
    ((keep _ (by decide)).trans dim) (by rw [leftQ,ctop,heap];have :=live true;omega)
    (by rw [sameAddr,ctop,heap];omega) (fun i hi j hj=>by change ‖plainQ c true n i j‖≤1;rw [cm i hi j hj];exact unit true i hi j hj)
  rw [sameAddr] at rL old2
  have fr:g.indices 31≤h.indices 31:=by rw [heap2,ctop];omega
  have rR':FinalQRecord n (finalBits n) (tailAddress false a) (h.indices 31) h.memory qR
      (fun p i j=>complexPlane p (plainQ a false n i j)):=by
    apply rR.transport fr
    · intro o ho;apply old2 <;> omega
    · intro p j hj
      have bound:=rR.columns p;have start:=(fresh p).1
      apply old2 <;> omega
    · intro p i hi
      have bound:=rR.biases p;have start:=(fresh p).2
      apply old2 <;> omega
  let q:=fun side:Bool=>if side then qL else qR
  let mat:=fun side:Bool=>if side then plainQ c true n else plainQ a false n
  refine ⟨_,_,q,mat,execute_sequence _ _ _ _ _ _ _ first hg second,halted_sequence _ _ _ hh,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change u+1+v≤_;have :=two_final_q_tariff n L n1 L1 budget;omega
  · intro side;cases side
    · exact rR'
    · exact rL
  · intro side;cases side
    · exact fun _ _ _ _=>rfl
    · exact cm
  · intro side;cases side
    · exact emptyR
    · exact emptyL
  · change h.indices 31=_;rw [heap2,ctop,heap];omega
  · intro x hx gap;exact (old2 x (by change x<g.indices 31;rw [heap];omega) (gap true)).trans (old x hx (gap false))
  · intro k hk;exact (keep2 k hk).trans (keep k hk)
  · intro side p;cases side
    · exact fresh p
    · have u:=freshL p
      have l:a.indices 31≤c.indices 31:=by rw [ctop,heap];omega
      exact ⟨l.trans u.1,l.trans u.2⟩
end NLARootBatch.FinalQ
end
