module

public import SpectralRegularisation.Implementation.RootBatchWidenOneMomentSideWork
public import SpectralRegularisation.Implementation.RootBatchWidenTablesTransportWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 24576
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
local instance(k:ℕ):Decidable (rowKeeps k):=by unfold rowKeeps;infer_instance
local instance(c k:ℕ):Decidable (sweepRegs c k):=by unfold sweepRegs;infer_instance
local instance(k:ℕ):Decidable (bankKeeps k):=by unfold bankKeeps;infer_instance
local instance(side:Bool)(k:ℕ):Decidable (sideKeeps side k):=by unfold sideKeeps;infer_instance
def pairedSides:=sequenceProgram (oneSide false) (oneSide true)
structure PairReady (n m:ℕ)(a f:MachineState):Prop where
  rC:f.indices 187536=a.indices 31
  rG:f.indices 187537=expandedGBase (a.indices 31) n m
  lC:f.indices 187538=expandedEnd (a.indices 31) n m
  lG:f.indices 187539=expandedGBase (expandedEnd (a.indices 31) n m) n m
  front:f.indices 31=expandedEnd (expandedEnd (a.indices 31) n m) n m
  rt:EmbeddedTables n m (a.indices 187530) (a.indices 187531) (a.indices 187480) (f.indices 187536) (f.indices 187537) a.memory f.memory
  lt:EmbeddedTables n m (a.indices 187532) (a.indices 187533) (a.indices 187481) (f.indices 187538) (f.indices 187539) a.memory f.memory
  pre:∀x,x<a.indices 31 → f.memory x=a.memory x
  nat:∀ k,sideKeeps true k → sideKeeps false k → f.indices k=a.indices k
  re:∀ k,realKeeps k → f.registers k=a.registers k
theorem paired_tables (n m:ℕ)(a:MachineState)(pc:a.pc=0)(n0:a.indices 187515=n)(m0:a.indices 187500=m)
    (R:TailSpans false n m a)(L:TailSpans true n m a):
    ∃ t f,execute pairedSides t a=some f ∧ Halted pairedSides f ∧ t≤2*configuredPrice n m+43 ∧ PairReady n m a f:=by
  obtain ⟨t,b,go,hh,time,rC,rG,rH,rm,rf,rw0⟩:=one_side false n m a pc n0 m0 R
  let c:={b with pc:=0}
  have before:a.indices 31≤c.indices 31:=by change _≤b.indices 31;rw [rH];unfold expandedEnd expandedGBase;omega
  have cC:c.indices 187532=a.indices 187532:=rf.ix _ (by decide)
  have cG:c.indices 187533=a.indices 187533:=rf.ix _ (by decide)
  have cH:c.indices 187481=a.indices 187481:=rf.ix _ (by decide)
  have lc:TailSpans true n m c:=by
    constructor
    · change c.indices 187532+_≤_;rw [cC];exact L.coeff.trans before
    · change c.indices 187533+_≤_;rw [cG];exact L.gram.trans before
    · change c.indices 187481+_≤_;rw [cH];exact L.head.trans before
  obtain ⟨v,f,ex,halt,bill,lC,lG,lH,lm,lf,lw0⟩:=one_side true n m c rfl ((rf.ix _ (by decide)).trans n0) ((rf.ix _ (by decide)).trans m0) lc
  have btop:c.indices 31=expandedEnd (a.indices 31) n m:=rH
  have rrC:f.indices 187536=a.indices 31:=(lf.ix _ (by decide)).trans rC
  have rrG:f.indices 187537=expandedGBase (a.indices 31) n m:=(lf.ix _ (by decide)).trans rG
  change f.indices 187538=c.indices 31 at lC
  change f.indices 187539=expandedGBase (c.indices 31) n m at lG
  refine ⟨_,_,execute_sequence (oneSide false) (oneSide true) _ _ _ _ _ go hh ex,halted_sequence _ _ _ halt,by omega,
    ⟨rrC,rrG,lC.trans btop,lG.trans (congrArg (fun x=>expandedGBase x n m) btop),lH.trans (congrArg (fun x=>expandedEnd x n m) btop),?_,?_,?_,?_,?_⟩⟩
  · change EmbeddedTables n m _ _ _ (f.indices 187536) (f.indices 187537) a.memory f.memory
    rw [rrC,rrG]
    apply rw0.transport (oldEnd:=a.indices 31) (newEnd:=c.indices 31) R.coeff R.gram R.head
    · rw [btop];unfold expandedEnd expandedGBase;omega
    · rw [btop];rfl
    · exact fun _ _=>rfl
    · exact fun x hx=>lm x (Or.inl hx)
  · change EmbeddedTables n m _ _ _ (f.indices 187538) (f.indices 187539) a.memory f.memory
    rw [lC,lG]
    change EmbeddedTables n m (c.indices 187532) (c.indices 187533) (c.indices 187481) (c.indices 31) (expandedGBase (c.indices 31) n m) c.memory f.memory at lw0
    rw [cC,cG,cH] at lw0
    apply lw0.transport (oldEnd:=a.indices 31) (newEnd:=expandedEnd (c.indices 31) n m) L.coeff L.gram L.head
    · unfold expandedEnd expandedGBase;omega
    · rfl
    · exact fun x hx=>rm x (Or.inl hx)
    · exact fun _ _=>rfl
  · exact fun x hx=>(lm x (Or.inl (lt_of_lt_of_le hx before))).trans (rm x (Or.inl hx))
  · exact fun k kl kr=>(lf.ix k kl).trans (rf.ix k kr)
  · exact fun k h=>(lf.re k h).trans (rf.re k h)
end NLARootBatch.MomentEmbed
end
