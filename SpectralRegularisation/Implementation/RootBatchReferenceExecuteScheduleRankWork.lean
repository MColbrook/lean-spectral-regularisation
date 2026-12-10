module

public import SpectralRegularisation.Implementation.RootBatchReferenceFirstCoarseScheduleWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOccupiedNeighborhoodMassWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence NLANaturalIndexCode
def scheduleRankFee (k T h top m:ℕ):ℕ:=(T+1-h)*(m*(38*Nat.clog 2 (k+1)+133)+10)+118+11*Nat.clog 2 (top+1)+11*Nat.clog 2 (k+1)
def scheduleRankStep(side:Bool):=sequenceProgram (guardedCoarseSchedule side) (program markFeatureRank)
def scheduleRankIx(k:ℕ):Prop:=coarseScheduleIx k ∧ k∉rankIndexChanges ∧ k≠190521 ∧ k≠190529
def scheduleRankRx(k:ℕ):Prop:=coarseScheduleRx k ∧ k∉rankRealChanges
instance(k:ℕ):Decidable (scheduleRankIx k):=inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
instance(k:ℕ):Decidable (scheduleRankRx k):=inferInstanceAs (Decidable (_ ∧ _))
theorem execute_schedule_rank {n d p floor top h T base B E:ℕ} (side:Bool)(x:Fin (n-d)→ℂ)(j:Fin (n-d)){R:ℕ→ℕ→ℂ}
    (a:MachineState)(pc:a.pc=0)(sources:TicketSpatialSource x T base top a)(ready:SpatialLevelReady x h base a)
    (windows:FirstCellRank x h j→PublishedWindow p floor (recordOf side a) top x h j R a.memory)(header:recordOf side a+12≤top)
    (rank:a.indices 190521=j.val)(ht:h≤T)(old:top≤B)(slab:a.indices 191520=B)(limit:a.indices 191521=E)
    (front:a.indices 31=E)(stride:a.indices 191522=(T+1)*(n-d))(rad:∀ i,‖x i‖≤2):
    let S:=pairScheduleBase B T (n-d) h j.val
    let H:=T+1-h
    let m:=neighborhoodDegree x h j
    ∃ t f,execute (scheduleRankStep side) t a=some f ∧ Halted (scheduleRankStep side) f ∧ t≤scheduleRankFee (n-d) T h top m ∧
      f.indices 31=E ∧ f.indices 190521=j.val+1 ∧ f.indices 190345=h ∧ f.registers 190368=a.registers 190368 ∧
      (∀ (yes:FirstCellRank x h j) v,v<H→∀ o:Fin (windows yes).rows.length,PairTicket x (h+v) (windows yes).rows[o.val]
        (S+2*(v*(windows yes).rows.length+o.val)) f.memory) ∧
      (∀ z,z<S ∨ S+2*(H*m)≤z → f.memory z=a.memory z) ∧
      (∀ k,scheduleRankIx k → f.indices k=a.indices k) ∧ ∀ k,scheduleRankRx k → f.registers k=a.registers k:=by
  classical
  intro S H m
  have pre:∃ t f,execute (guardedCoarseSchedule side) t a=some f ∧ Halted (guardedCoarseSchedule side) f ∧
    t+3≤scheduleRankFee (n-d) T h top m ∧ f.indices 31=E ∧ f.indices 190345=h ∧ f.registers 190368=a.registers 190368 ∧
    (∀ (yes:FirstCellRank x h j) v,v<H→∀ o:Fin (windows yes).rows.length,PairTicket x (h+v) (windows yes).rows[o.val]
      (S+2*(v*(windows yes).rows.length+o.val)) f.memory) ∧
    (∀ z,z<S ∨ S+2*(H*m)≤z → f.memory z=a.memory z) ∧
    (∀ k,coarseScheduleIx k → k∉rankIndexChanges → f.indices k=a.indices k) ∧ ∀ k,coarseScheduleRx k → k∉rankRealChanges → f.registers k=a.registers k:=by
    by_cases yes:FirstCellRank x h j
    · let w:=windows yes
      obtain ⟨t,f,run,hf,price,cap,lev,power,words,frame,idx,re⟩:=first_coarse_schedule side x j a pc sources ready w header rank yes ht
        (slab.symm ▸ old) stride rad
      have size:w.rows.length=m:=cached_neighborhood_count w yes
      have nr:w.rows.length≤n-d:=by simpa only [Fintype.card_fin] using List.Nodup.length_le_card w.uniqueR
      have mem:w.rowPtr≤top:=by have:=w.packed.rowLive;omega
      have logN:=Nat.clog_mono_right 2 (Nat.add_le_add_right nr 1)
      have logP:=Nat.clog_mono_right 2 (Nat.add_le_add_right mem 1)
      refine ⟨t,f,run,hf,?_,cap.trans limit,lev,power,?_,?_,idx,re⟩
      · unfold scheduleRankFee;rw [size] at price logN;omega
      · intro flag v lt o
        simpa only [S,slab] using words v lt o
      · intro z out;exact frame z (by simpa only [S,slab,size,H] using out)
    · obtain ⟨t,f,go,hf,cost,mem,ix,rr⟩:=skip_coarse_schedule side x j a pc ready rank yes
      exact ⟨t,f,go,hf,by unfold scheduleRankFee;omega,(ix _ (by decide)).trans front,(ix _ (by decide)).trans ready.level,
        rr _ (by decide),fun no=>False.elim (yes no),fun z _=>congrFun mem z,fun k _=>ix k,fun k _=>rr k⟩
  obtain ⟨t,b,go,hb,time,ft,lev,rg,out,frame,ix,rr⟩:=pre
  let b0:MachineState:={b with pc:=0}
  obtain ⟨next,hn,_⟩:=program_correct markFeatureRank b0 rfl
  have step:=mark_feature_rank b0
  have ord:b0.indices 190521=j.val:=(ix _ (by decide) (by decide)).trans rank
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hb next,halted_sequence _ _ _ hn,?_,
    (step.2 _ (by decide) (by decide)).trans ft,step.1.trans (congrArg (·+1) ord),
    (step.2 _ (by decide) (by decide)).trans lev,(congrFun (run_reals markFeatureRank b0) _).trans rg,?_,?_,?_,?_⟩
  · change t+1+2≤_;omega
  · intro yes v lt o
    change PairTicket _ _ _ _ (run markFeatureRank b0).memory
    rw [run_memory];exact out yes v lt o
  · intro z bound;exact (congrFun (run_memory markFeatureRank b0) z).trans (frame z bound)
  · intro k keep;exact (step.2 k keep.2.2.1 keep.2.2.2).trans (ix k keep.1 keep.2.1)
  · intro k keep;exact (congrFun (run_reals markFeatureRank b0) k).trans (rr k keep.1 keep.2)
end NLARootBatch.MomentGeometry
end
