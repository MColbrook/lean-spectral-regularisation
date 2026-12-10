module

public import SpectralRegularisation.Implementation.RootBatchReferenceAccurateComputedBlockWork
public import SpectralRegularisation.Implementation.RootBatchMomentTicketGuardWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
structure ActivePairControls (a:MachineState)(side:Bool)(k q dir h i g F P width rows inv:ℕ):Prop where
  dimension:a.indices 192407=k
  liveDimension:a.indices 190522=k
  features:a.indices 192408=q
  directory:a.indices (gramDirectoryPort side)=dir
  coarseLevel:a.indices 192400=h
  coarseRank:a.indices 192401=i
  fineLevel:a.indices 190345=g
  Fbase:a.indices 192300=F
  Pbase:a.indices 192200=P
  stride:a.indices 192201=productSlotSize k q
  colCount:a.indices 192402=width
  rowCount:a.indices 192403=rows
  inverse:a.indices 192404=inv
def ticketFetchKept(k:ℕ):Prop:=featureLabelsKept k ∧ k∉[185240,185241,185242,192304,190436,190521,192473]
instance(k:ℕ):Decidable (ticketFetchKept k):=inferInstanceAs (Decidable (_ ∧ _))
theorem fetch_feature_labels_at {n d p floor top g addr:ℕ}(side:Bool)(x:Fin (n-d)→ℂ)(j:Fin (n-d))(R:ℕ→ℕ→ℂ)
    {memory:ℕ→ℝ}(a:MachineState)(pc:a.pc=0)(w:PublishedWindow p floor addr top x g j R memory)(same:a.memory=memory)(address:recordOf side a=addr):
    ∃ t f,execute (fetchFeatureLabels side) t a=some f ∧ Halted (fetchFeatureLabels side) f ∧
      t≤48+11*Nat.clog 2 (w.colPtr+1)+11*Nat.clog 2 (w.cols.length+1) ∧
      f.indices 190482=w.colPtr ∧ f.indices 190483=w.cols.length ∧ f.memory=a.memory ∧
      (∀ z,featureLabelsKept z → f.indices z=a.indices z) ∧ ∀ z,4≤z → f.registers z=a.registers z:=by
  subst addr;subst memory;exact fetch_feature_labels side x j R a pc w
theorem active_pair_headers {n d p floor top h i g q F P width rows inv dir:ℕ} (side:Bool)(x:Fin (n-d)→ℂ)
    (j:Fin (n-d))(R:ℕ→ℕ→ℂ)(a:MachineState)(pc:a.pc=0)
    (J:PublishedWindow p floor (descriptorAddress dir (n-d) g j.val) top x g j R a.memory)
    (ctl:ActivePairControls a side (n-d) q dir h i g F P width rows inv)
    (ticket:a.memory (a.indices 192460+1)=(j.val:ℝ)):
    ∃ u b v c,execute readMomentTicketRank u a=some b ∧ Halted readMomentTicketRank b ∧
      execute (fetchFeatureLabels side) v {b with pc:=0}=some c ∧ Halted (fetchFeatureLabels side) c ∧
      u+v≤71+11*Nat.clog 2 (j.val+1)+11*Nat.clog 2 (J.colPtr+1)+11*Nat.clog 2 (J.cols.length+1) ∧
      PairOperandPorts c (n-d) q h i g j.val (c.indices 192406) (c.indices 192405) F P width rows inv J.colPtr J.cols.length ∧
      c.memory=a.memory ∧ (∀ k,ticketFetchKept k → c.indices k=a.indices k) ∧ ∀ k,4≤k → c.registers k=a.registers k:=by
  obtain ⟨u,b,go,hb,fee,rank,sort,bm,bi,br⟩:=read_moment_ticket_rank a pc j.val ticket
  let b0:MachineState:={b with pc:=0}
  have fm:b0.memory=a.memory:=bm
  have addr:recordOf side b0=descriptorAddress dir (n-d) g j.val:=by
    unfold recordOf
    rw [show b0.indices (gramDirectoryPort side)=dir from (bi _ (by cases side <;> decide) (by cases side <;> decide)).trans ctl.directory,
      show b0.indices 190522=n-d from (bi _ (by decide) (by decide)).trans ctl.liveDimension,
      show b0.indices 190345=g from (bi _ (by decide) (by decide)).trans ctl.fineLevel,show b0.indices 190521=j.val from sort]
  obtain ⟨v,c,fetch,hc,cost,list,count,cm,ci,cr⟩:=fetch_feature_labels_at side x j R b0 rfl J fm addr
  have ix(k:ℕ)(kept:ticketFetchKept k):c.indices k=a.indices k:=
    (ci k kept.1).trans (bi k kept.1.1 kept.2)
  have ports:PairOperandPorts c (n-d) q h i g j.val (c.indices 192406) (c.indices 192405) F P width rows inv J.colPtr J.cols.length:=
    ⟨(ix _ (by decide)).trans ctl.dimension,(ix _ (by decide)).trans ctl.features,(ix _ (by decide)).trans ctl.coarseLevel,
     (ix _ (by decide)).trans ctl.coarseRank,(ix _ (by decide)).trans ctl.fineLevel,(ci _ (by decide)).trans rank,rfl,rfl,
     (ix _ (by decide)).trans ctl.Fbase,(ix _ (by decide)).trans ctl.Pbase,(ix _ (by decide)).trans ctl.stride,
     (ix _ (by decide)).trans ctl.rowCount,(ix _ (by decide)).trans ctl.colCount,(ix _ (by decide)).trans ctl.inverse,list,count⟩
  change v≤48+11*Nat.clog 2 (J.colPtr+1)+11*Nat.clog 2 (J.cols.length+1) at cost
  exact ⟨u,b,v,c,go,hb,fetch,hc,by omega,ports,cm.trans bm,ix,fun k low=>(cr k low).trans (br k low)⟩
end NLARootBatch.MomentGeometry
end
