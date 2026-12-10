module

public import SpectralRegularisation.Implementation.RootBatchReferenceTicketsAfterProductsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOpenTaylorArenaWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentGeometry
open NLARootBatch.MomentConstruction DeterministicSpectralRegularisation
open scoped BigOperators
structure AtlasProductState {n d p floor top start T r s B E:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{U:Fin (n-d)→Fin r→ℂ}
    {R:ℕ→ℕ→ℂ}{seed:MachineState}(bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed)
    (feat old:MachineState):Prop where
  done:FeaturePrefix bk (T+1) 0 feat
  limit:E=B+featureSlabSize T (n-d) (r*s)
  endAddr:old.indices 31=productSlabEnd E (n-d) (r*s) (T+1)
  frozen:∀z,z<E → old.memory z=feat.memory z
  products:∀h (hl:h<T+1)(i:Fin (n-d))(first:FirstCellRank x h i),
    ComputedColumns p floor (descriptorAddress (seed.indices (gramDirectoryPort side)) (n-d) h i.val) E (r*s) h (r*s) i
      (bk.record h hl i first) (fun b j=>NLAPolynomialDegree.readComplex feat.memory (featureSlabSlot B (n-d) (r*s) h i.val) (j*(r*s)+b)) old
theorem measured_arena_entry {n d p floor top start T r s B E:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{U:Fin (n-d)→Fin r→ℂ}
    {R:ℕ→ℕ→ℂ}{seed feat old a:MachineState}{bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed}
    (fx:AtlasProductState bk feat old)(tk:AtlasTicketState bk old a)(np:1≤n)(unit:∀ c,(∑i,Complex.normSq (U i c))≤1)(rad:∀i,‖x i‖≤2):
    let k:=n-d
    let q:=r*s
    let W:=(T+1)*k*q
    ∃ f,execute openTaylorArena 20 {a with pc:=0}=some f ∧ Halted openTaylorArena f ∧ AtlasInput bk feat old f ∧
      f.indices 190345=0 ∧ f.indices 190521=0 ∧ f.indices 190522=k ∧ f.indices 190524=T+1 ∧
      f.indices 192100=a.indices 31 ∧ f.indices 192104=W ∧ f.indices 192101=W+k+1 ∧ f.memory=a.memory:=by
  classical
  intro k q W
  let a0:MachineState:={a with pc:=0}
  obtain ⟨f,go,hf,B0,D0,W0,front,lv,ri,nw,mx,ak,aq,mem,re,keep⟩:=open_taylor_arena a0 rfl
  have dim:a0.indices 190490=k:=tk.source.size
  have level:a0.indices 190302=T:=tk.source.height
  have width:a0.indices 192302=q:=tk.width
  have stride:f.indices 192101=W+k+1:=by rw [D0,dim,level,width]
  have topOld:top≤old.indices 31:=by rw [fx.endAddr];exact (bk.upper.trans bk.room).trans (Nat.le_add_right _ _)
  have oldLive:old.indices 31≤f.indices 192100:=by rw [B0];change old.indices 31≤a.indices 31;rw [tk.endAddr];apply Nat.le_add_right
  have idx(z:ℕ)(ok:atlasInitSafe z):f.indices z=a.indices z:=keep z ok
  have mm:f.memory=a.memory:=mem
  have src:TicketSpatialSource x T start top f:=tk.source.transport (by
    intro z good
    have safe:∀i,i∈ticketSourcePorts → atlasInitSafe i:=by decide +kernel
    exact idx z (safe z good)) (fun z _=>congrFun mm z)
  have prep:AtlasInput bk feat old f:=by
    refine ⟨fx.done,fx.limit,fx.endAddr,fx.frozen,fx.products,np,unit,rad,src,topOld,fun z lo=>(congrFun mm z).trans (tk.words z lo),
      (idx _ (by cases side <;>decide)).trans tk.directory,ak.trans dim,aq.trans width,
      (idx _ (by decide)).trans tk.features,(idx _ (by decide)).trans tk.products,
      (idx _ (by decide)).trans tk.productStride,(idx _ (by decide)).trans tk.stride,oldLive,
      fun z lo=>(congrFun mm z).trans (tk.frozen z lo),?_,?_,?_,?_,?_⟩
    · rw [B0,stride,front,dim,level,width]
    · rw [stride];omega
    · rw [stride];unfold W q k;omega
    · rw [idx _ (by decide),tk.base,B0];exact tk.endAddr.ge
    · intro h hl i yes v hv o
      rw [idx _ (by decide),mm];exact tk.tickets h hl i yes v hv o
  exact ⟨f,go,hf,prep,lv,ri,nw.trans dim,mx.trans (congrArg (·+1) level),B0,by rw [W0,dim,level,width],stride,mm⟩
end NLARootBatch.MomentGeometry
end
