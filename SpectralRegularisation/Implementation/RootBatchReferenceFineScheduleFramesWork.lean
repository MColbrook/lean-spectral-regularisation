module

public import SpectralRegularisation.Implementation.RootBatchReferenceScheduleFineCellWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAFastL1RecordMemory
def fineIndexKept (q:ℕ):Prop:=5≤q ∧ q∉lookupIndexChanges ∧ q∉heapChanges ∧ q∉[190438,190436,185240,185241,185242,190511,190512,190513,190514,190515,190516,190517,190570,190571,190572]
def fineRealKept (q:ℕ):Prop:=4≤q ∧ q∉lookupRealChanges ∧ q∉[190361,190363,190438,190440,190441,190495,190496,190572]
instance(q:ℕ):Decidable (fineIndexKept q):=inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
instance(q:ℕ):Decidable (fineRealKept q):=inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem canonical_pair_guard_frames {n h:ℕ} (x:Fin n→ℂ) (i:Fin n) (B:ℕ) (a:MachineState) (pc:a.pc=0)
    (rad:∀ j,‖x j‖≤2) (saved:a.indices 190570=i.val)
    (rdy:WindowReady x h B (sourceKey (cellWidth h) (x i)) a):
    let I:=sourceKey (cellWidth h) (x i)
    ∃ t f,execute canonicalPairGuard t a=some f ∧ Halted canonicalPairGuard f ∧ t≤27*Nat.clog 2 (n+1)+80 ∧
      LocatedRange x h I (f.indices 190436) (f.indices 190360) ∧ f.indices 190436<f.indices 190360 ∧
      (f.indices 190571=1 ↔ ((spatialPermutation x h).symm i).val=f.indices 190436) ∧
      (f.indices 190571=0 ∨ f.indices 190571=1) ∧ f.memory=a.memory ∧
      (∀ k,fineIndexKept k → f.indices k=a.indices k) ∧ ∀ k,(4≤k ∧ k∉lookupRealChanges ∧ k∉[190361,190363,190438]) → f.registers k=a.registers k:=by
  intro I
  obtain ⟨u,b,go,hb,uc,bm,range,sort,ix,rx⟩:=locate_offset x h B 0 I (0,0) a pc rad rdy
  have atCenter:offsetCell 0 I (0,0)=I:=by simp [offsetCell]
  rw [atCenter] at range
  have occ:=range.occupied.mpr ⟨i,rfl⟩
  let e:={b with pc:=0}
  have rows:ReadsRows e.memory (e.indices 114352) (sortedCells x h):=by
    change ReadsRows b.memory (b.indices 114352) _;rw [bm,sort];exact rdy.stored.rows
  obtain ⟨v,g,j,look,hg,vc,read,key,earliest,gm,gi,gr⟩:=read_first_representative x h I e rfl rows range occ
  let e':={g with pc:=0}
  have ord:e'.indices 190570=i.val:=(gi 190570 (by decide) (by decide)).trans ((ix 190570 (by decide) (by decide) (by decide) (by decide)).trans saved)
  obtain ⟨w,f,cmp,hf,wc,mark,bin,fm,fr,fi⟩:=compare_source_ordinals e' rfl
  have low:f.indices 190436=b.indices 190436:=(fi _ (by decide)).trans (gi _ (by decide) (by decide))
  have hi:f.indices 190360=b.indices 190360:=(fi _ (by decide)).trans (gi _ (by decide) (by decide))
  have id:j=i ↔ ((spatialPermutation x h).symm i).val=b.indices 190436:=by
    have ej:((spatialPermutation x h).symm j).val=b.indices 190436:=congrArg Fin.val earliest
    constructor
    · rintro rfl;exact ej
    · intro same;apply (spatialPermutation x h).symm.injective;apply Fin.ext;exact ej.trans same.symm
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hb (execute_sequence _ _ _ _ _ _ _ look hg cmp),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,by change LocatedRange x h I (f.indices _) (f.indices _);rwa [low,hi],
    by change f.indices _<f.indices _;rwa [low,hi],?_,bin,fm.trans (gm.trans bm),?_,?_⟩
  · change u+1+(v+1+w)≤_;omega
  · change f.indices 190571=1 ↔ _=f.indices 190436
    rw [low,←id,mark,ord,show e'.indices 185241=j.val from read]
    exact ⟨fun e=>Fin.ext e.symm,fun e=>congrArg Fin.val e.symm⟩
  · intro k ok;rcases ok with ⟨lo,p,q,g⟩;simp at g
    exact (fi _ (by tauto)).trans ((gi _ lo (by simp;tauto)).trans (ix k p q (by tauto) (by tauto)))
  · intro k ok;rcases ok with ⟨lo,g,safe⟩;simp at safe
    exact (congrFun fr k).trans ((gr k lo).trans (rx k g (by tauto) (by tauto) (by tauto)))
theorem prepare_canonical_center_frames {n h start T:ℕ} (x:Fin n→ℂ) (i:Fin n) (prior:GridKey)
    (a:MachineState) (pc:a.pc=0) (rdy:WindowReady x h start prior a)
    (dep:a.indices 190302=T) (hT:h≤T) (ix:a.indices 185241=i.val) (path:PathWords x T (a.indices 190340) a.memory i):
    ∃ f,execute prepareCanonicalCenter 19 a=some f ∧ Halted prepareCanonicalCenter f ∧
      WindowReady x h start (sourceKey (cellWidth h) (x i)) f ∧ f.indices 190570=i.val ∧ f.memory=a.memory ∧
      (∀ k,fineIndexKept k → f.indices k=a.indices k) ∧ ∀ k,fineRealKept k → f.registers k=a.registers k:=by
  obtain ⟨b,load,hb,xw,yw,bm,bi,br⟩:=load_source_test_keys x false i a pc dep rdy.level ix hT path
  let e:={b with pc:=0}
  obtain ⟨f,copy,hf,saved,xx,yy,fm,fi,fr⟩:=publish_pair_center e rfl
  have mem:f.memory=a.memory:=fm.trans bm
  have idx(j:ℕ)(q:j≠190572)(r:j≠190570)(outside:j<190513 ∨ 190517<j):f.indices j=a.indices j:=(fi j q r).trans (bi j outside)
  have rr:WindowReady x h start (sourceKey (cellWidth h) (x i)) f:=by
    refine ⟨(idx _ (by decide) (by decide) (by decide)).trans rdy.dimension,(idx _ (by decide) (by decide) (by decide)).trans rdy.level,
      (idx _ (by decide) (by decide) (by decide)).trans rdy.stride,(idx _ (by decide) (by decide) (by decide)).trans rdy.startAddr,
      (idx _ (by decide) (by decide) (by decide)).trans rdy.depth,(idx _ (by decide) (by decide) (by decide)).trans rdy.leaves,
      (fr _ (by decide)).trans ((br _ (by decide) (by decide)).trans rdy.radix),xx.trans xw,yy.trans yw,?_,?_⟩
    · rw [idx 31 (by decide) (by decide) (by decide)];exact rdy.room
    · rw [mem];exact rdy.stored
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ load hb copy,halted_sequence _ _ _ hf,rr.relocated _,
    saved.trans ((bi _ (by decide)).trans ix),mem,by intro j keep;have g:=keep.2.2.2;simp at g;exact idx j (by tauto) (by tauto) (by omega),
    by intro j keep;have g:=keep.2.2;simp at g;exact (fr j (by simp;tauto)).trans (br j (by tauto) (by tauto))⟩
theorem schedule_fine_cell_frames {n h T B:ℕ} (x:Fin n→ℂ) (rows:List (Fin n)) (prior:GridKey)
    (a:MachineState) (pc:a.pc=0) (rdy:WindowReady x h B prior a) (dep:a.indices 190302=T) (hT:h≤T)
    (rad:∀ i,‖x i‖≤2) (words:StoredOrdinals rows (a.indices 190480) a.memory) (fit:a.indices 190575<rows.length)
    (paths:∀ i,PathWords x T (a.indices 190340) a.memory i):
    let i:=rows[a.indices 190575]
    let I:=sourceKey (cellWidth h) (x i)
    ∃ t f,execute scheduleFineCell t a=some f ∧ Halted scheduleFineCell f ∧ t≤38*Nat.clog 2 (n+1)+117 ∧
      LocatedRange x h I (f.indices 190436) (f.indices 190360) ∧ f.indices 190436<f.indices 190360 ∧
      (f.indices 190571=1 ↔ ((spatialPermutation x h).symm i).val=f.indices 190436) ∧
      (f.indices 190571=0 ∨ f.indices 190571=1) ∧ f.memory=a.memory ∧
      (∀ q,fineIndexKept q → f.indices q=a.indices q) ∧ ∀ q,fineRealKept q → f.registers q=a.registers q:=by
  intro i I
  obtain ⟨t,b,first,hb,tc,id,bm,bi,br⟩:=read_listed_ordinal rows 190480 190575 a pc words fit
  let e:={b with pc:=0}
  have r:WindowReady x h B prior e:=by
    refine ⟨(bi _ (by decide) (by decide)).trans rdy.dimension,(bi _ (by decide) (by decide)).trans rdy.level,
      (bi _ (by decide) (by decide)).trans rdy.stride,(bi _ (by decide) (by decide)).trans rdy.startAddr,
      (bi _ (by decide) (by decide)).trans rdy.depth,(bi _ (by decide) (by decide)).trans rdy.leaves,
      (br _ (by decide)).trans rdy.radix,(br _ (by decide)).trans rdy.cx,(br _ (by decide)).trans rdy.cy,?_,?_⟩
    · change _≤b.indices 31;rw [bi _ (by decide) (by decide)];exact rdy.room
    · change StoredSpatialLevel x h _ b.memory;rw [bm];exact rdy.stored
  have path:PathWords x T (e.indices 190340) e.memory i:=by
    change PathWords x T (b.indices 190340) b.memory i;rw [bi _ (by decide) (by decide),bm];exact paths i
  obtain ⟨g,point,hg,window,save,gm,gi,gr⟩:=prepare_canonical_center_frames x i prior e rfl r ((bi _ (by decide) (by decide)).trans dep) hT id path
  obtain ⟨v,f,guard,hf,vc,range,occ,exactFlag,flagBin,fm,fi,fr⟩:=canonical_pair_guard_frames x i B {g with pc:=0} rfl rad save (window.at_pc 0)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first hb (execute_sequence _ _ _ _ _ _ _ point hg guard),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,range,occ,exactFlag,flagBin,fm.trans (gm.trans bm),
    by intro q gp;have g:=gp.2.2.2;simp at g;exact (fi q gp).trans ((gi q gp).trans (bi q gp.1 (by simp;tauto))),
    by intro q gp;have g:=gp.2.2;simp at g;exact (fr q ⟨gp.1,gp.2.1,by simp;tauto⟩).trans ((gr q gp).trans (br q gp.1))⟩
  change t+1+(19+1+v)≤_;omega
end NLARootBatch.MomentGeometry
end
