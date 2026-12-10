module

public import SpectralRegularisation.Implementation.RootBatchReferenceAtlasLevelControlsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTaylorLevelAreasWork
public import SpectralRegularisation.Implementation.RootBatchReferenceConsumedRowTariffWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed NLABalancedRecoveryStageSequence NLANaturalIndexCode
theorem execute_atlas_level {n d p floor top start T r s B E h g:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
    {U:Fin (n-d)→Fin r→ℂ} {R:ℕ→ℕ→ℂ} {seed features old a:MachineState}
    (bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed) (hist:FeaturePrefix bk (T+1) 0 features)
    (last:E=B+featureSlabSize T (n-d) (r*s)) (final:old.indices 31=productSlabEnd E (n-d) (r*s) (T+1))
    (same:∀ z,z<E → old.memory z=features.memory z) (h0:h<T+1)(g0:g<T+1)
    (i:Fin (n-d)) (ic:FirstCellRank x h i) 
    (depth:h≤g)
    (ctl:ActivePairControls a side (n-d) (r*s) (seed.indices (gramDirectoryPort side)) h i.val g B E
      (bk.record h h0 i ic).cols.length (bk.record h h0 i ic).rows.length (bk.record h h0 i ic).invPtr)
    (cached:ComputedColumns p floor (descriptorAddress (seed.indices (gramDirectoryPort side)) (n-d) h i.val) E (r*s) h (r*s) i
      (bk.record h h0 i ic) (fun b z=>NLAPolynomialDegree.readComplex features.memory (featureSlabSlot B (n-d) (r*s) h i.val) (z*(r*s)+b)) old)
    (n1:1≤n)(unit:∀ c,(∑ z,Complex.normSq (U z c))≤1)(positive:0<a.indices 192101)
    (rows:(g+1)*(n-d)*(r*s)≤a.indices 192101)(cols:(h*(n-d)+i.val)*(r*s)+r*s≤a.indices 192101)
    (room:a.indices 192100+2*(a.indices 192101)^2≤a.indices 31)
    (previous:old.indices 31≤a.indices 192100) (current:a.indices 192100≤a.indices 31) (frozen:∀ z,z<old.indices 31 → a.memory z=old.memory z)
    (ticketRoom:a.indices 192460+2*(bk.record h h0 i ic).rows.length≤a.indices 192100)
    (tickets:∀o:Fin (bk.record h h0 i ic).rows.length,PairTicket x g (bk.record h h0 i ic).rows[o.val]
      (a.indices 192460+2*o.val) a.memory)
    (pc:a.pc=0)(ranges:∀ j:Fin (n-d),FirstCellRank x g j→∃l u,LocatedRange x g (sortedRankCell x g j) l u):
    let k:=n-d
    let q:=r*s
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    let I:=bk.record h h0 i ic
    let A:=a.indices 192100
    let D:=a.indices 192101
    ∃t f,execute (atlasLevelBody side) t a=some f ∧ Halted (atlasLevelBody side) f ∧
      t≤I.rows.length*ticketRowRate k top q+8 ∧ f.indices 192460=a.indices 192460+2*I.rows.length ∧
      f.indices 190345=g+1 ∧ f.indices 192467=a.indices 192467+1 ∧ a.indices 31≤f.indices 31 ∧
      (∀ z,atlasLevelKept z → f.indices z=a.indices z) ∧
      (∀ z,z<A → f.memory z=a.memory z) ∧ (∀ z,z<a.indices 31 → ¬coarsePairTouch A D k q g h i.val z → f.memory z=a.memory z) ∧
      ∀ j:Fin k,FirstCellRank x g j→spatialPermutation x g j∈I.rows→∀ b v:Fin q,
        ‖NLAPolynomialDegree.readComplex f.memory (measuredPairAddress A D k q g j.val h i.val b.val v.val) 0-
            trueTaylorPair x U G g h j i b v‖≤128*(k:ℝ)^2*((2:ℝ)^p)⁻¹:=by
  classical
  intro k q G I A D
  obtain ⟨start,hs,_⟩:=program_correct startTicketRows a pc
  let a0:MachineState:={run startTicketRows a with pc:=0}
  have mm:a0.memory=a.memory:=run_memory startTicketRows a
  obtain ⟨zero,num,ix⟩:=start_ticket_rows a
  have bas:a0.indices 192100=A:=ix 192100 (by decide)
  have wid:a0.indices 192101=D:=ix 192101 (by decide)
  have ptr:a0.indices 192460=a.indices 192460:=ix 192460 (by decide)
  have front:a0.indices 31=a.indices 31:=ix 31 (by decide)
  have rw0:(g+1)*k*q≤a0.indices 192101:=wid.symm ▸ rows
  have cl0:(h*k+i.val)*q+q≤a0.indices 192101:=wid.symm ▸ cols
  let L:=geometricRowLayout x U G h g i I.rows I.uniqueR top (a0.indices 192460) (a0.indices 192100) (a0.indices 192101) a0.memory ((2:ℝ)^p)⁻¹ rw0 cl0
  obtain ⟨t,b,go,hb,price,done,_,_⟩:=consume_geometric_ticket_rows bk hist last final same h0 g0 i ic depth ctl.start_rows cached n1 unit
    (wid.symm ▸ positive) rw0 cl0 (by rw [bas,wid,front];exact room) (bas.symm ▸ previous) (by rw [bas,front];exact current)
    (fun z low=>(congrFun mm z).trans (frozen z low)) zero (num.trans ctl.rowCount)
    (by rw [ptr,bas];exact ticketRoom) (by intro o;rw [ptr,mm];exact tickets o)
  have tariff:=geometric_row_tariff (U:=U) i I depth ranges (a0.indices 192460) (a0.indices 192100) (a0.indices 192101) a0.memory rw0 cl0
  have cost:t≤I.rows.length*ticketRowRate k top q+1:=price.trans tariff
  let b0:MachineState:={b with pc:=0}
  obtain ⟨advance,ha,_⟩:=program_correct tickAtlasLevel b0 rfl
  obtain ⟨lev,ord,fx⟩:=tick_atlas_level b0
  let out:=relocateState (program startTicketRows).length (relocateState (scanAtlasRows side).length (run tickAtlasLevel b0))
  have om:out.memory=b.memory:=run_memory tickAtlasLevel b0
  refine ⟨_,out,execute_sequence _ _ _ _ _ _ _ start hs (execute_sequence _ _ _ _ _ _ _ go hb advance),
    halted_sequence _ _ _ (halted_sequence _ _ _ ha),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 2+1+(t+1+3)≤_;omega
  · exact (fx _ (by decide)).trans (done.cursor.trans (congrArg (·+2*I.rows.length) ptr))
  · exact lev.trans (congrArg (·+1) ((done.ix _ (by decide +kernel)).trans ((ix 190345 (by decide)).trans ctl.fineLevel)))
  · exact ord.trans (congrArg (·+1) ((done.ix _ (by decide +kernel)).trans (ix 192467 (by decide))))
  · change a.indices 31≤(run tickAtlasLevel b0).indices 31;rw [fx 31 (by decide),←front];exact done.grows
  · intro z zz;have ex:=zz.2;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ex
    exact (fx z (by simp;tauto)).trans ((done.ix z zz.1).trans (ix z (by simp;tauto)))
  · intro z lo;exact (congrFun om z).trans ((done.freeze z (bas.symm ▸ lo)).trans (congrFun mm z))
  · intro z fit ex
    apply (congrFun om z).trans;apply Eq.trans _ (congrFun mm z)
    apply done.outside z (front.symm ▸ fit)
    intro j _ touch
    apply ex
    have qv:=layout_touch_subset L j z touch
    simpa only [L,geometricRowLayout,bas,wid] using qv
  · intro j yes mem b' v
    obtain ⟨o,ol,eq⟩:=List.mem_iff_getElem.mp mem
    let ord':Fin I.rows.length:=⟨o,ol⟩
    have index:(spatialPermutation x g).symm I.rows[o]=j:=by rw [eq];simp
    have on:=first_ticket_on (tickets ord') (index.symm ▸ yes)
    have enabled:L.enabled ord':=by change a0.memory (a0.indices 192460+2*o)=1;rw [ptr,mm];exact on
    have accurate:=done.earlier o ol ol enabled b' v
    rw [om]
    change ‖NLAPolynomialDegree.readComplex b.memory (measuredPairAddress (a0.indices 192100) (a0.indices 192101) k q g
      ((spatialPermutation x g).symm I.rows[o]).val h i.val b'.val v.val) 0-
      trueTaylorPair x U G g h ((spatialPermutation x g).symm I.rows[o]) i b' v‖≤128*(k:ℝ)^2*((2:ℝ)^p)⁻¹ at accurate
    rw [bas,wid,index] at accurate
    exact accurate
end NLARootBatch.MomentGeometry
end
