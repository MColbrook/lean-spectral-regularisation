module

public import SpectralRegularisation.Implementation.RootBatchReferenceFetchPairSupportWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRestoreTicketCursorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 2400000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
theorem pair_family_saved {n lo T B:ℕ}{x:Fin n→ℂ}{rows:List (Fin n)}{a:MachineState}
    (fam:PairLevelFamily x rows lo T B a):PairLevelFamily x rows lo T B (savedPairRadix {a with pc:=0}):=by
  have old:=fam.inputs.ready
  have rad:(savedPairRadix a).registers 190368=a.registers 190368:=by simp [savedPairRadix]
  exact ⟨⟨⟨old.dimension,old.level,old.stride,old.startAddr,old.depth,old.leaves,rad.trans old.radix,old.room,old.stored⟩,
    fam.inputs.depth,fam.inputs.rowCount,fam.inputs.rowWords,fam.inputs.rowFit,⟨fam.inputs.table.bound,fam.inputs.table.words⟩,fam.inputs.pathFit,fam.inputs.path⟩,
    fam.below,fam.room,fam.stored⟩
def writeCoarseSchedule (side:Bool):=sequenceProgram (fetchPairSupport side)
    (sequenceProgram savePairRadix (sequenceProgram fineLevelSweep closePairSchedule))
def coarseScheduleIx (q:ℕ):Prop:=coarseLabelsKept q ∧ q∉[31,191523,191528,191529,192400,192401,192403,191510,191511,190575] ∧
    pairLevelIKept q ∧ q∉[31,190345,191529]
def coarseScheduleRx(q:ℕ):Prop:=4≤q ∧ pairLevelRKept q ∧ q∉[191513,191514,190368]
instance(q:ℕ):Decidable (coarseScheduleIx q):=inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
instance(q:ℕ):Decidable (coarseScheduleRx q):=inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem write_coarse_schedule {n d p floor top h T base:ℕ} (side:Bool) (x:Fin (n-d)→ℂ) (i:Fin (n-d))
    {R:ℕ→ℕ→ℂ} (a:MachineState)(pc:a.pc=0) (sources:TicketSpatialSource x T base top a)
    (win:PublishedWindow p floor (recordOf side a) top x h i R a.memory)
    (lh:a.indices 190345=h)(rank:a.indices 190521=i.val)(radix:a.registers 190368=(2:ℝ)^h)(ht:h≤T)
    (beforeSlab:top≤a.indices 191520)(stride:a.indices 191522=(T+1)*(n-d))(bound:∀ j,‖x j‖≤2):
    let S:=pairScheduleBase (a.indices 191520) T (n-d) h i.val
    let H:=T+1-h
    ∃ t f,execute (writeCoarseSchedule side) t a=some f ∧ Halted (writeCoarseSchedule side) f ∧
      t≤H*(win.rows.length*(38*Nat.clog 2 (n-d+1)+133)+10)+75+11*Nat.clog 2 (win.rowPtr+1)+11*Nat.clog 2 (win.rows.length+1) ∧
      f.indices 31=a.indices 191521 ∧ f.indices 190345=h ∧ f.registers 190368=a.registers 190368 ∧
      (∀ v,v<H → ∀ o:Fin win.rows.length,PairTicket x (h+v) win.rows[o.val] (S+2*(v*win.rows.length+o.val)) f.memory) ∧
      (∀ z,z<S ∨ S+2*(H*win.rows.length)≤z → f.memory z=a.memory z) ∧
      (∀ k,coarseScheduleIx k → f.indices k=a.indices k) ∧ ∀ k,coarseScheduleRx k → f.registers k=a.registers k:=by
  intro S H
  obtain ⟨u,b,read,hb,fee,inputs,zero,first,steps,front,level,baseRank,count,bm,bi,br⟩:=
    fetch_pair_support side x i a pc sources win lh rank radix ht beforeSlab stride
  let b0:MachineState:={b with pc:=0}
  obtain ⟨save,hs⟩:=save_pair_radix b0 rfl
  let c:=savedPairRadix b0
  have family:PairLevelFamily x win.rows h T base c:=pair_family_saved inputs
  obtain ⟨v,g,scan,hg,price,term,tickets,out,gi,gr⟩:=all_fine_support_levels c family bound zero first steps
  let g0:MachineState:={g with pc:=0}
  obtain ⟨f,restore,hf,cap,height,power,mem,fi,fr⟩:=close_pair_schedule g0 rfl
  let endp:=relocateState (fetchPairSupport side).length (relocateState savePairRadix.length (relocateState fineLevelSweep.length f))
  have saved:c.registers 191514=b.registers 190368:=by simp [c,savedPairRadix,b0]
  refine ⟨_,endp,execute_sequence _ _ _ _ _ _ _ read hb (execute_sequence _ _ _ _ _ _ _ save hs (execute_sequence _ _ _ _ _ _ _ scan hg restore)),
    halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ hf)),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change v≤H*(win.rows.length*(38*Nat.clog 2 (n-d+1)+133)+10)+1 at price
    change u+1+(2+1+(v+1+6))≤_;omega
  · exact cap.trans ((gi _ (by decide)).trans (bi _ (by decide) (by decide)))
  · exact height.trans ((gi _ (by decide)).trans level)
  · exact power.trans ((gr _ (by decide)).trans (saved.trans (br _ (by decide))))
  · intro v inside o
    obtain witness:=tickets v inside o
    change PairTicket _ _ _ (c.indices 31+2*(v*win.rows.length+o.val)) g.memory at witness
    change PairTicket _ _ _ (S+2*(v*win.rows.length+o.val)) f.memory
    rw [mem,←show c.indices 31=S from front];exact witness
  · intro z outer;exact (congrFun mem z).trans ((out z (by simpa only [show c.indices 31=S from front] using outer)).trans (congrFun bm z))
  · intro k keep;exact (fi k keep.2.2.2).trans ((gi k keep.2.2.1).trans (bi k keep.1 keep.2.1))
  · intro k keep
    have ok:=keep.2.2;simp at ok
    have savedOther:c.registers k=b.registers k:=by simp [c,savedPairRadix,b0,Function.update_apply,ok]
    exact (fr k (by simp;tauto)).trans ((gr k keep.2.1).trans (savedOther.trans (br k keep.1)))
end NLARootBatch.MomentGeometry
end
