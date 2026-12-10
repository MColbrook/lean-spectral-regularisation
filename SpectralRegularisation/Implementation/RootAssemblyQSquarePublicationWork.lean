module

public import SpectralRegularisation.Implementation.RootAssemblyQPersistentPortsWork
public import SpectralRegularisation.Implementation.RootAssemblyQStoredTailWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.FinalQ
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed NLARootBatch.TriangularPreparation

theorem publish_square_record (left : Bool) (a : MachineState) (pc : a.pc=0) (n b origin : ℕ)
    (raw:ℕ→ℕ→ℂ) (pack:PackedSquare raw n b origin a) (n1:1≤n) (budget:(2*n)^4≤2^b)
    (room:tailAddress left a+21≤origin) :
    ∃ t f q,execute (publishPackedQ left) t a=some f ∧ Halted (publishPackedQ left) f ∧ t≤135 ∧
      FinalQRecord n b (tailAddress left a) (f.indices 31) f.memory q (fun p i j=>complexPlane p (raw i j)) ∧
      (∀ p:Bool,origin≤q (if p then 4 else 3) ∧ origin≤q (if p then 6 else 5)) ∧
      (∀ k,7≤k → q k=0) ∧ (∀ y,y<tailAddress left a ∨ tailAddress left a+21≤y → f.memory y=a.memory y) ∧ f.indices 31=a.indices 31 := by
  obtain ⟨g,eg,hg,addr,zero,regs,mem,ix⟩:=tail_select left a pc
  let c:MachineState:={g with pc:=0}
  obtain ⟨u,f,ef,hf,time,nwords,rwords,saved,_,ft,_⟩:=save_tail c rfl
  let q:=fun k=>g.indices (natSource k)
  have col(p:Bool):q (if p then 4 else 3)=a.indices (planeColumn p):=by
    cases p <;> exact ix _ (by decide)
  have bias(p:Bool):q (if p then 6 else 5)=a.indices (planeBias p):=by
    cases p <;> exact ix _ (by decide)
  have front:f.indices 31=a.indices 31:=ft.trans (ix _ (by decide))
  have old(y:ℕ)(outside:y<tailAddress left a ∨ tailAddress left a+21≤y):f.memory y=a.memory y:=by
    apply (saved y ?_).trans (congrFun mem y)
    change y<g.indices 133005 ∨ g.indices 133005+21≤y
    rwa [addr]
  have field(o k:ℕ)(member:(o,k)∈groupRealFields):f.memory (tailAddress left a+o)=a.registers (realSource o):=by
    have z:=rwords (o,k) member
    change f.memory (g.indices 133005+o)=g.registers (realSource o) at z
    rw [addr] at z;exact z.trans (congrFun regs _)
  have cs(p:Bool):origin≤a.indices (planeColumn p) ∧ a.indices (planeColumn p)+n≤a.indices 31:=by
    have h:=pack.address
    cases p
    · rw [h.realColumn,h.frontier];omega
    · rw [h.imagColumn,h.frontier];omega
  have bs(p:Bool):origin≤a.indices (planeBias p) ∧ a.indices (planeBias p)+n≤a.indices 31:=by
    have h:=pack.address
    cases p
    · rw [h.realBias,h.frontier];omega
    · rw [h.imagBias,h.frontier];omega
  refine ⟨_,_,q,execute_sequence _ _ _ _ _ _ _ eg hg ef,halted_sequence _ _ _ hf,?_,
    ⟨?_,(ix _ (by decide)).trans pack.rows,(ix _ (by decide)).trans pack.cols,(ix _ (by decide)).trans pack.bits,
     (field 15 132730 (by decide)).trans pack.mesh,(field 16 132731 (by decide)).trans pack.limit,
     (field 17 132732 (by decide)).trans pack.radix,(field 18 132733 (by decide)).trans pack.place,
     n1,budget,fun p i hi j hj=>bounded_plane p _ (pack.bounds i hi j hj),?_,?_,?_⟩,?_,?_,old,front⟩
  · change 4+1+u≤_;omega
  · intro x hx;have z:=nwords x hx;change f.memory (g.indices 133005+x.1)=(q x.1:ℝ) at z;rwa [addr] at z
  · intro p;change q _+n≤f.indices 31;rw [col,front];exact (cs p).2
  · intro p;change q _+n≤f.indices 31;rw [bias,front];exact (bs p).2
  · intro p;change Resident _ _ _ _ _ (q _) (q _) f.memory;rw [col,bias]
    exact ⟨fun j hj=>(old _ (Or.inr (by have :=(cs p).1;omega))).trans ((pack.data p).columns j hj),
      fun i hi=>(old _ (Or.inr (by have :=(bs p).1;omega))).trans ((pack.data p).biases i hi)⟩
  · intro p;rw [col,bias];exact ⟨(cs p).1,(bs p).1⟩
  · intro k hk;change g.indices (natSource k)=0
    have h:natSource k=183042:=by unfold natSource;split <;> omega
    rwa [h]
end NLARootBatch.FinalQ
end
