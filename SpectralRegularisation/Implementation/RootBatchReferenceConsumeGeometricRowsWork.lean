module

public import SpectralRegularisation.Implementation.RootBatchReferenceGeometricRowLayoutWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed
theorem consume_geometric_ticket_rows {n d p floor top start T r s B E h g:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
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
    (zero:a.indices 192461=0)(amount:a.indices 192462=(bk.record h h0 i ic).rows.length)
    (ticketRoom:a.indices 192460+2*(bk.record h h0 i ic).rows.length≤a.indices 192100)
    (tickets:∀o:Fin (bk.record h h0 i ic).rows.length,PairTicket x g (bk.record h h0 i ic).rows[o.val]
      (a.indices 192460+2*o.val) a.memory):
    let I:=bk.record h h0 i ic
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    let L:=geometricRowLayout x U G h g i I.rows I.uniqueR top (a.indices 192460) (a.indices 192100) (a.indices 192101)
        a.memory ((2:ℝ)^p)⁻¹ rows cols
    ∃ t f,execute (scanAtlasRows side) t {a with pc:=0}=some f ∧ Halted (scanAtlasRows side) f ∧
      t≤(∑j∈Finset.range I.rows.length,(L.scene.fee j+2))+1 ∧ AtlasRowPrefix L.scene a I.rows.length f ∧
      f.indices 192461=I.rows.length ∧ f.indices 192462=I.rows.length:=by
  classical
  intro I G L
  apply run_atlas_rows side L.scene a zero amount rfl current room
  intro j bound st cur num v
  let o:Fin I.rows.length:=⟨j,bound⟩
  let rep:=I.rows[o.val]
  let st0:MachineState:={st with pc:=0}
  have keep(z:ℕ)(k:visitTicketKept z):st0.indices z=a.indices z:=v.ix z k
  have A:st0.indices 192100=a.indices 192100:=keep _ (by decide +kernel)
  have D:st0.indices 192101=a.indices 192101:=keep _ (by decide +kernel)
  have addr:st0.indices 192460=a.indices 192460+2*j:=v.cursor
  have ctrl:=ctl.visit (f:=st0) keep
  have tr:st0.indices 192460+2≤a.indices 192100:=by rw [addr];change a.indices 192460+2*I.rows.length≤_ at ticketRoom;omega
  have eqbit:st0.memory (st0.indices 192460)=a.memory (a.indices 192460+2*j):=by
    change st.memory (st0.indices 192460)=_
    rw [v.freeze _ (by omega),addr]
  have tick:PairTicket x g rep (st0.indices 192460) st0.memory:=by
    rw [addr]
    apply (tickets o).transport
    intro z low endW;exact v.freeze _ (by change z<a.indices 192460+2*j+2 at endW;omega)
  have fr:∀z,z<old.indices 31→st0.memory z=old.memory z:=fun z lt=>(v.freeze z (lt.trans_le previous)).trans (frozen z lt)
  have m:rep∈I.rows:=List.getElem_mem _
  obtain ⟨t,f,go,hf,price,advance,bump,grow,ix,protect,out,hit⟩:=visit_stored_geometric_ticket bk hist last final same h0 g0 i ic depth rep m ctrl
    tick cached n1 unit rfl (D.symm ▸ positive) (D.symm ▸ rows) (D.symm ▸ cols) (by rw [A,D];exact room.trans v.grows)
    (A.symm ▸ previous) (by rw [A];exact current.trans v.grows) fr
  refine ⟨t,f,go,hf,?_,advance,bump.trans (congrArg (·+1) cur),grow,ix,fun z bound small=>protect z bound (A.symm ▸ small),?_,?_⟩
  · change t≤(if b:j<I.rows.length then _ else 0)
    rw [dif_pos bound];simpa only [eqbit,L,geometricRowLayout,rep,o] using price
  · intro z fit outside
    apply out z fit
    intro b hb v' hv
    constructor
    · intro eq;apply outside;exact ⟨bound,⟨v',hv⟩,⟨b,hb⟩,Or.inl (by simpa only [A,D,L,TaylorRowLayout.addr,geometricRowLayout,rep,o] using eq)⟩
    · intro eq;apply outside;exact ⟨bound,⟨v',hv⟩,⟨b,hb⟩,Or.inr (by simpa only [A,D,L,TaylorRowLayout.addr,geometricRowLayout,rep,o] using eq)⟩
  · intro hj yes alpha beta
    have bit:st0.memory (st0.indices 192460)=1:=eqbit.trans yes
    obtain ⟨_,_,valid⟩:=hit bit
    simpa only [A,D,L,TaylorRowLayout.addr,geometricRowLayout,rep,o,trueTaylorPair,G] using valid alpha beta
end NLARootBatch.MomentGeometry
end
