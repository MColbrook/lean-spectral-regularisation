module

public import SpectralRegularisation.Implementation.RootAssemblyMomentActualReferenceIntegerGramsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
theorem retain_both_bank_addresses (side:Bool) (s:MachineState) (pc:s.pc=0) (n d p:ℕ) (R:ℕ→ℕ→ℂ)
    (n2:2≤n) (hd:d≤n) (dim:s.indices 180000=n) (count:s.indices 185150=d) (prec:s.indices 186203=p)
    (live:s.indices (gramRBank side)+2*(n*n)≤s.indices 31)
    (input:∀ i<n,∀ j<n,NLAPolynomialDegree.readComplex s.memory (s.indices (gramRBank side)) (j*n+i)=R i j)
    (bound:∀ i<n,∀ j<n,‖R i j‖≤4):
    ∃t f,execute (retainedGram side) t s=some f ∧ Halted (retainedGram side) f ∧
      f.indices (gramRBank side)=s.indices (gramRBank side) ∧
      t≤3*Nat.clog 2 (2*n)+18+4200*n*n*(momentPackingBits n p+1) ∧
      s.indices 31≤f.indices (gramResultPort side) ∧ MeasuredTailGram n d p R (f.indices (gramResultPort side)) f ∧
      f.indices 180000=n ∧ f.indices (oppositeBank side)=s.indices (oppositeBank side) ∧
      f.indices 185150=d ∧ f.indices 186203=p ∧ f.indices (gramResultPort (!side))=s.indices (gramResultPort (!side)) ∧
      (∀ x,x<s.indices 31 →f.memory x=s.memory x) ∧
      (∀ i:ℕ, 186000 ≤ i → i < 186128 → f.indices i=s.indices i ∧ f.registers i=s.registers i):=by
  obtain ⟨u,a,run,ha,cost,old,span,words,N,active,mem,back⟩:=requested_tail_gram side s pc n d p R n2 hd dim count prec live input bound
  obtain ⟨other,cut,_,precA,_,_,upper⟩:=requested_gram_preserves_sources side run
  let c:MachineState:={a with pc:=0}
  obtain ⟨ex,hf,_⟩:=program_correct (publishGramSide side) c rfl
  let f:=NLANaturalIndexCode.run (publishGramSide side) c
  have fm:f.memory=a.memory:=run_memory _ _
  have fr:f.registers=a.registers:=by cases side <;>rfl
  have dest:f.indices (gramResultPort side)=a.indices 186215:=by cases side <;>simp [f,c,publishGramSide,gramResultPort,NLANaturalIndexCode.run,applyAssignment,destination,value]
  have keep(i:ℕ)(ne:i≠gramResultPort side)(ne2:i≠186239):f.indices i=a.indices i:=by
    change (NLANaturalIndexCode.run (publishGramSide side) c).indices i=c.indices i
    apply run_index_outside;intro x hx e
    have no:i∉(publishGramSide side).map destination:=by simp [publishGramSide,destination,ne,ne2]
    exact no (List.mem_map.mpr ⟨x,hx,e.symm⟩)
  have ft:f.indices 31=a.indices 31:=keep _ (by cases side <;>decide) (by decide)
  refine ⟨u+1+2,relocateState (requestedGram side).length f,execute_sequence _ _ _ _ _ _ _ run ha ex,
    halted_sequence _ _ _ hf,(keep _ (by cases side <;>decide) (by cases side <;>decide)).trans active,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact dest.symm ▸ old
  · constructor
    · change f.indices (gramResultPort side)+_≤f.indices 31;rw [dest,ft];exact span
    · intro i j;change ‖NLAPolynomialDegree.readComplex f.memory (f.indices (gramResultPort side)) _-_‖≤_
      rw [dest,fm];exact words i j
  · exact (keep _ (by cases side <;>decide) (by decide)).trans N
  · exact (keep _ (by cases side <;>decide) (by cases side <;>decide)).trans other
  · exact (keep _ (by cases side <;>decide) (by decide)).trans (cut.trans count)
  · exact (keep _ (by cases side <;>decide) (by decide)).trans (precA.trans prec)
  · exact (keep _ (by cases side <;>decide) (by cases side <;>decide)).trans (upper _ (by cases side <;>decide))
  · intro x hx;exact (congrFun fm x).trans (mem x hx)
  · intro i lo hi;exact ⟨(keep i (by cases side <;>simp [gramResultPort] <;>omega) (by omega)).trans (back i lo hi).1,(congrFun fr i).trans (back i lo hi).2⟩
end NLARootBatch.MomentConstruction
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
theorem measured_grams_both_addresses (s:MachineState) (pc:s.pc=0) (n d p:ℕ) (R:Bool→ℕ→ℕ→ℂ)
    (n2:2≤n) (hd:d≤n) (dim:s.indices 180000=n) (count:s.indices 185150=d) (prec:s.indices 186203=p)
    (live:∀ side,s.indices (gramRBank side)+2*(n*n)≤s.indices 31)
    (input:∀ side,∀ i<n,∀ j<n,NLAPolynomialDegree.readComplex s.memory (s.indices (gramRBank side)) (j*n+i)=R side i j)
    (bound:∀ side,∀ i<n,∀ j<n,‖R side i j‖≤4):
    ∃t f,execute bothRetainedGrams t s=some f ∧ Halted bothRetainedGrams f ∧
      (∀ side,f.indices (gramRBank side)=s.indices (gramRBank side)) ∧
      t≤2*(3*Nat.clog 2 (2*n)+18+4200*n*n*(momentPackingBits n p+1))+1 ∧
      (∀ side,s.indices 31≤f.indices (gramResultPort side) ∧ MeasuredTailGram n d p (R side) (f.indices (gramResultPort side)) f) ∧
      f.indices 180000=n ∧ f.indices 185150=d ∧ f.indices 186203=p ∧
      (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧
      (∀ i:ℕ, 186000 ≤ i → i < 186128 → f.indices i=s.indices i ∧ f.registers i=s.registers i):=by
  obtain ⟨u,a,first,ha,aright,c1,ar,right,N,other,cut,P,_,memory,safe⟩:=retain_both_bank_addresses false s pc n d p (R false) n2 hd dim count prec (live false) (input false) (bound false)
  let c:MachineState:={a with pc:=0}
  change a.indices (gramRBank true)=s.indices (gramRBank true) at other
  have grow:s.indices 31≤a.indices 31:=by have:=right.span;omega
  have bank:c.indices (gramRBank true)=s.indices (gramRBank true):=other
  have read(i:ℕ)(hi:i<n)(j:ℕ)(hj:j<n):NLAPolynomialDegree.readComplex c.memory (c.indices (gramRBank true)) (j*n+i)=R true i j:=by
    rw [bank];apply Eq.trans _ (input true i hi j hj);apply gram_read_before (a:=s) (b:=c) memory
    have cap:=live true;have up:=Nat.mul_le_mul_right n hj;rw [Nat.succ_mul] at up;omega
  obtain ⟨v,g,second,hg,aleft,c2,bl,left,GN,right2,GC,GP,saved,frame,last⟩:=retain_both_bank_addresses true c rfl n d p (R true) n2 hd N cut P (by rw [bank];exact (live true).trans grow) read (bound true)
  change g.indices (gramResultPort false)=a.indices (gramResultPort false) at saved
  change a.indices 31≤g.indices (gramResultPort true) at bl
  have grow2:a.indices 31≤g.indices 31:=by have:=left.span;omega
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first ha second,halted_sequence _ _ _ hg,?_,by omega,?_,GN,GC,GP,?_,?_⟩
  · intro side;cases side
    · exact right2.trans aright
    · exact aleft.trans other
  · intro side;cases side
    · change s.indices 31≤g.indices (gramResultPort false) ∧ MeasuredTailGram n d p (R false) (g.indices (gramResultPort false)) _
      rw [saved];refine ⟨ar,⟨right.span.trans grow2,?_⟩⟩
      intro i j
      change ‖NLAPolynomialDegree.readComplex g.memory (a.indices (gramResultPort false)) _-_‖≤_
      rw [gram_read_before (a:=c) (b:=g) frame];exact right.entries i j
      let m:=tailOrder (n-d)
      have q:n-d≤m:=by dsimp [m,tailOrder];omega
      have upto:=Nat.mul_le_mul_right m (j.isLt.trans_le q);rw [Nat.succ_mul] at upto
      have ii:=i.isLt.trans_le q
      have cap:=right.span;change a.indices (gramResultPort false)+2*(m*m)≤a.indices 31 at cap
      change a.indices (gramResultPort false)+2*(j.val*m+i.val)+1<a.indices 31;omega
    · exact ⟨grow.trans bl,⟨left.span,left.entries⟩⟩
  · intro x hx;exact (frame _ (hx.trans_le grow)).trans (memory x hx)
  · intro i lo hi;exact ⟨(last i lo hi).1.trans (safe i lo hi).1,(last i lo hi).2.trans (safe i lo hi).2⟩
end NLARootBatch.MomentConstruction
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootIndividualReference NLARootLocalStagePotential NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport
  NLARootBatch.OccupiedGroups NLARootBatch.PrecisionGroups NLAIndividualReferenceSelector NLARootBatch.MomentGeometry
theorem observed_grams_head_addresses {p:Parameters} {A base:CMatrix p.n} {k:ℕ} {b ready selected:MachineState}
    (obs:RoundObservation p A base k b ready selected) (flag:selected.indices 114016=2) (a:MachineState) (pc:a.pc=0)
    (dim:a.indices 180000=p.n) (n2:2≤p.n) (R:Bool→ℕ→ℕ→ℂ)
    (live:∀ side,a.indices (gramRBank side)+2*(p.n*p.n)≤a.indices 31)
    (input:∀ side,∀ i<p.n,∀ j<p.n,NLAPolynomialDegree.readComplex a.memory (a.indices (gramRBank side)) (j*p.n+i)=R side i j)
    (norm:∀ side,∀ i<p.n,∀ j<p.n,‖R side i j‖≤4):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let level:=orderedLevel levels
    let τ:=spatialCutoff p.n
    let d:=highCount level τ
    let precision:=momentPrecision τ p.n
    a.indices 180012=groupCount level → (∀ g,StoredRun level (a.indices 180013) g a.memory) →
    ∃ t f,execute observedGramProgram t a=some f ∧ Halted observedGramProgram f ∧
      (∀ side,f.indices (gramRBank side)=a.indices (gramRBank side)) ∧
      t≤observedGramClock p.n (groupCount level) d τ ∧
      (∀ side,a.indices 31≤f.indices (gramResultPort side) ∧ MeasuredTailGram p.n d precision (R side) (f.indices (gramResultPort side)) f) ∧
      f.indices 180000=p.n ∧ f.indices 185150=d ∧ f.indices 186203=precision ∧ f.indices 185151=τ ∧ f.indices 190302=τ+14 ∧ f.indices 190379=taylorDepth τ p.n ∧
      (∀ i:Fin p.n,i.val<d ↔ τ<2^(level i)) ∧ d*τ≤322*p.n*p.L ∧ d≤p.n ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀ i:ℕ, 186000 ≤ i → i < 186128 → f.indices i=a.indices i ∧ f.registers i=a.registers i):=by
  intro levels level τ d prec count rows
  obtain ⟨u,s,first,hs,time,cut,threshold,accuracy,degree,tree,mem,ordering,mass,leN,_,N,_,ix,re⟩:=
    setup_observed_moments obs flag a pc dim count rows
  change s.indices 185150=d at cut
  change s.indices 186203=prec at accuracy
  rw [cut] at mass leN ordering
  let c:MachineState:={s with pc:=0}
  have top:c.indices 31=a.indices 31:=ix _ (by decide) (by decide) (by decide) (by decide)
  have ptr(side:Bool):c.indices (gramRBank side)=a.indices (gramRBank side):=by
    cases side <;>exact ix _ (by decide) (by decide) (by decide) (by decide)
  have bound(side:Bool):c.indices (gramRBank side)+2*(p.n*p.n)≤c.indices 31:=by rw [ptr,top];exact live side
  have reads(side:Bool)(i:ℕ)(hi:i<p.n)(j:ℕ)(hj:j<p.n):NLAPolynomialDegree.readComplex c.memory (c.indices (gramRBank side)) (j*p.n+i)=R side i j:=by
    rw [ptr];change NLAPolynomialDegree.readComplex s.memory _ _=_;rw [mem];exact input side i hi j hj
  obtain ⟨v,g,second,hg,stable,bill,banks,order,head,pr,old,back⟩:=measured_grams_both_addresses c rfl p.n d prec R n2 leN N cut accuracy bound reads norm
  have extra:=both_grams_keep_tree_depths second
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first hs second,halted_sequence _ _ _ hg,fun side=>(stable side).trans (ptr side),?_,?_,order,head,pr,extra.1.trans threshold,(extra.2 _ (by decide)).trans tree,(extra.2 _ (by decide)).trans degree,ordering,mass,leN,?_,?_⟩
  · change u+1+v≤observedGramClock p.n (groupCount level) d τ
    change u≤13*groupCount level+8*Nat.clog 2 (2*p.n)+11*Nat.clog 2 (d+1)+62 at time
    unfold observedGramClock;change v≤2*(3*Nat.clog 2 (2*p.n)+18+4200*p.n*p.n*(momentPackingBits p.n (momentPrecision τ p.n)+1))+1 at bill;omega
  · intro side;exact ⟨top ▸ (banks side).1,⟨(banks side).2.span,(banks side).2.entries⟩⟩
  · intro x hx;exact (old x (top ▸ hx)).trans (congrFun mem x)
  · intro i lo hi
    have cx:c.indices i=a.indices i:=ix _ (by omega) (by unfold highIndexChanges;simp;omega) (by simp;omega) (by omega)
    have cr:c.registers i=a.registers i:=re _ (by omega) (by omega)
    exact ⟨(back _ lo hi).1.trans cx,(back _ lo hi).2.trans cr⟩
end NLARootBatch.MomentConstruction
end
