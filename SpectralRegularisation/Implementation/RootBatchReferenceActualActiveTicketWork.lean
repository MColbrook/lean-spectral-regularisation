module

public import SpectralRegularisation.Implementation.RootBatchReferenceActivePairHeadersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open NLABalancedRecoveryStageSequence DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed

theorem active_ticket_from_computed_tables {n d p floor top start T r s B E h g:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
    {U:Fin (n-d)→Fin r→ℂ} {R:ℕ→ℕ→ℂ} {seed features old a:MachineState}
    (bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed) (hist:FeaturePrefix bk (T+1) 0 features)
    (last:E=B+featureSlabSize T (n-d) (r*s)) (final:old.indices 31=productSlabEnd E (n-d) (r*s) (T+1))
    (same:∀ z,z<E → old.memory z=features.memory z) (h0:h<T+1)(g0:g<T+1)
    (i j:Fin (n-d)) (ic:FirstCellRank x h i) (jc:FirstCellRank x g j) 
    (depth:h≤g) (rep:Fin (n-d))
    (active:rep∈(bk.record h h0 i ic).rows) (src:sourceKey (cellWidth g) (x rep)=sortedRankCell x g j)
    (ctl:ActivePairControls a side (n-d) (r*s) (seed.indices (gramDirectoryPort side)) h i.val g B E
      (bk.record h h0 i ic).cols.length (bk.record h h0 i ic).rows.length (bk.record h h0 i ic).invPtr)
    (ticket:a.memory (a.indices 192460+1)=(j.val:ℝ))
    (cached:ComputedColumns p floor (descriptorAddress (seed.indices (gramDirectoryPort side)) (n-d) h i.val) E (r*s) h (r*s) i
      (bk.record h h0 i ic) (fun b z=>NLAPolynomialDegree.readComplex features.memory (featureSlabSlot B (n-d) (r*s) h i.val) (z*(r*s)+b)) old)
    (n1:1≤n)(unit:∀ c,(∑ z,Complex.normSq (U z c))≤1) (pc:a.pc=0)(positive:0<a.indices 192101)
    (rows:(g*(n-d)+j.val)*(r*s)+r*s≤a.indices 192101)(cols:(h*(n-d)+i.val)*(r*s)+r*s≤a.indices 192101)
    (room:a.indices 192100+2*(a.indices 192101)^2≤a.indices 31)
    (previous:old.indices 31≤a.indices 192100) (current:a.indices 192100≤a.indices 31) (frozen:∀ z,z<old.indices 31 → a.memory z=old.memory z):
    let J:=bk.record g g0 j jc
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    ∃ t f c,execute (activeMomentPair side) t a=some f ∧ Halted (activeMomentPair side) f ∧
      t≤73+11*Nat.clog 2 (j.val+1)+11*Nat.clog 2 (J.colPtr+1)+11*Nat.clog 2 (J.cols.length+1)+
        (r*s)*(momentBlockFee J.cols.length (r*s) (blockLabels c) (blockPositions c)+2)+3 ∧
      c.memory=a.memory ∧ (∀ k,ticketFetchKept k → c.indices k=a.indices k) ∧
      MomentBlockPrefix c J.cols.length (r*s) (blockFWords c) (blockXWords c) (r*s) f ∧
      (∀ alpha beta:ℕ,momentBlockAddress c alpha beta=a.indices 192100+
        2*((((g*(n-d)+j.val)*(r*s)+alpha)*a.indices 192101)+((h*(n-d)+i.val)*(r*s)+beta))) ∧
      (∀ z,J.cols.length>z → 0<r*s → blockLabels c z<n-d ∧ blockPositions c z<n-d) ∧
      ∀ alpha beta:Fin (r*s),
        let F:=cellFeature x U g (sortedRankCell x g j) (splitTaylor alpha).1 (splitTaylor alpha).2.val
        let V:=cellFeature x U h (sortedRankCell x h i) (splitTaylor beta).1 (splitTaylor beta).2.val
        ‖NLAPolynomialDegree.readComplex f.memory (momentBlockAddress c alpha.val beta.val) 0-
          (∑ y,∑ t,star (F y)*G y t*V t)‖≤128*((n-d:ℕ):ℝ)^2*((2:ℝ)^p)⁻¹:=by
  classical
  intro J G
  have eOld:E≤old.indices 31:=by rw [final];exact Nat.le_add_right _ _
  have room0:top≤old.indices 31:=(bk.upper.trans bk.room).trans eOld
  have pre(z:ℕ)(low:z<top):a.memory z=seed.memory z:=(frozen z (low.trans_le room0)).trans
    ((same z ((low.trans_le bk.upper).trans_le bk.room)).trans (hist.frozen z (low.trans_le bk.upper)))
  let W:=cachedWindowCopy J (bk.fits g g0 j) pre
  obtain ⟨u,b,v,c,rank,hb,fetch,hc,cost,ports,mem,ix,regs⟩:=active_pair_headers side x j R a pc W ctl ticket
  let c0:MachineState:={c with pc:=0}
  have cPorts:PairOperandPorts c0 (n-d) (r*s) h i.val g j.val (c0.indices 192406) (c0.indices 192405) B E
      (bk.record h h0 i ic).cols.length (bk.record h h0 i ic).rows.length (bk.record h h0 i ic).invPtr J.colPtr J.cols.length:=
    ⟨ports.dimension,ports.features,ports.coarseLevel,ports.coarseRank,ports.fineLevel,ports.fineRank,rfl,rfl,
     ports.Fbase,ports.Pbase,ports.stride,ports.rowCount,ports.colCount,ports.inverse,ports.fineList,ports.fineCount⟩
  have base:c0.indices 192100=a.indices 192100:=ix _ (by decide)
  have width:c0.indices 192101=a.indices 192101:=ix _ (by decide)
  have front:c0.indices 31=a.indices 31:=ix _ (by decide)
  have row:momentRowOffset c0=(g*(n-d)+j.val)*(r*s):=by
    simp only [c0,momentRowOffset,ports.fineLevel,ports.dimension,ports.fineRank,ports.features]
  have col:momentColOffset c0=(h*(n-d)+i.val)*(r*s):=by
    simp only [c0,momentColOffset,ports.coarseLevel,ports.dimension,ports.coarseRank,ports.features]
  have safe(z:ℕ)(lo:z<old.indices 31):c0.memory z=old.memory z:=(congrFun mem z).trans (frozen z lo)
  obtain ⟨w,f,go,hf,fee,done,values⟩:=accurate_moment_block_from_computed_tables (a:=c0) bk hist last final same h0 g0
    i j ic jc depth rep active src cPorts cached n1 unit rfl (width.symm ▸ positive) (by rwa [row,width]) (by rwa [col,width])
    (by rwa [base,width,front]) (base.symm ▸ previous) (by rwa [base,front]) safe
  let cend:=relocateState (fetchFeatureLabels side).length f
  let out:=relocateState readMomentTicketRank.length cend
  have reached:MomentBlockPrefix c0 J.cols.length (r*s) (blockFWords c0) (blockXWords c0) (r*s) out:=
    ⟨done.count,done.front,done.indices,done.registers,done.outside,done.retained,done.done⟩
  refine ⟨_,out,c0,execute_sequence _ _ _ _ _ _ _ rank hb (execute_sequence _ _ _ _ _ _ _ fetch hc go),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,mem,ix,reached,?_,?_,?_⟩
  · change w≤(r*s)*(momentBlockFee J.cols.length (r*s) (blockLabels c0) (blockPositions c0)+2)+3 at fee
    change u+1+(v+1+w)≤_
    change u+v≤71+11*Nat.clog 2 (j.val+1)+11*Nat.clog 2 (J.colPtr+1)+11*Nat.clog 2 (J.cols.length+1) at cost
    omega
  · intro alpha beta;rw [moment_block_address,row,col,base,width]
  · intro z hz pos
    let witness:Fin (r*s):=⟨0,pos⟩
    exact (computed_block_entry (a:=c0) bk hist last final same h0 g0 i j ic jc witness witness depth rep active src cPorts cached
      n1 unit (base.symm ▸ previous) (by rwa [base,front]) safe).2.2.1 z hz
  · intro alpha beta;exact values alpha beta
end NLARootBatch.MomentGeometry
end
