module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalFeatureLayoutWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalFeatureSourcePortsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceMeasuredArenaEntryWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRestateAtlasInputWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
open scoped BigOperators
def buildTaylorInputs(side:Bool):=sequenceProgram (originalFeatureProducts side)
  (sequenceProgram (originalPairSchedule side) openTaylorArena)
def taylorSetupClock(T n k r s B p:ℕ):ℕ:=
  (T+1)*featureLevelFee k B r s+(T+1)*(pricedProductLevel k (r*s) (T+1) (B+featureSlabSize T k (r*s)) (momentPackingBits n p)+9)+47
  +((T+1)*((T+1)*(6561*k*(38*Nat.clog 2 (k+1)+133)+10*k)+k*(120+11*Nat.clog 2 (B+1)+11*Nat.clog 2 (k+1))+9)+19)+22
theorem build_taylor_inputs {n d p floor T start r s:ℕ} (side:Bool) (x:Fin (n-d)→ℂ)
    (U:Fin (n-d)→Fin r→ℂ) (R:ℕ→ℕ→ℂ) (a:MachineState) (pc:a.pc=0)
    (scene:@OriginalFeatureScene n d p floor T start r s side x U R a)(ctrl:ProductCacheControls n d p start a)
    (space:TicketSpatialSource x T start (a.indices 31) a)(npos:1≤n)(rad:∀i,‖x i‖≤2)(unit:∀c,(∑i,Complex.normSq (U i c))≤1):
    let B:=a.indices 31
    let E:=B+featureSlabSize T (n-d) (r*s)
    let k:=n-d
    let W:=(T+1)*k*(r*s)
    ∃(seed:MachineState)(bk:@FeatureSnapshot n d p floor B start (T+1) r s B E side x U R seed)
       (feat old:MachineState)(t:ℕ)(out:MachineState),execute (buildTaylorInputs side) t a=some out ∧ Halted (buildTaylorInputs side) out ∧
      t≤taylorSetupClock T n k r s B p ∧ AtlasInput bk feat old out ∧ out.indices 190345=0 ∧ out.indices 190521=0 ∧
      out.indices 190522=k ∧ out.indices 190524=T+1 ∧ out.indices 192104=W ∧ out.indices 192101=W+k+1 ∧
      out.indices 192100=pairScheduleEnd (productSlabEnd E k (r*s) (T+1)) T k ∧
      (∀z,z<B → out.memory z=a.memory z):=by
  intro B E k W
  obtain ⟨seed,bk,t,old,feat,ex,hf,fee,sm,sd,last,same,layout,done,columns⟩:=original_feature_layout side x U R a pc scene ctrl rad unit
  have product:AtlasProductState bk feat old:=⟨done,rfl,last,same,columns⟩
  have baseRoom:B≤E:=Nat.le_add_right _ _
  have stamp(z:ℕ)(before:z<B):old.memory z=seed.memory z:=(same z (before.trans_le baseRoom)).trans (done.frozen z before)
  have fo(z:ℕ)(before:z<B):old.memory z=a.memory z:=(stamp z before).trans (congrFun sm z)
  have ports:=original_feature_source_ports side ex
  have src:TicketSpatialSource x T start B old:=space.transport (fun j inside=>ports j (List.mem_append_left _ inside)) fo
  have dir:old.indices (gramDirectoryPort side)=seed.indices (gramDirectoryPort side):=
    (ports _ (by cases side <;>decide)).trans sd.symm
  have room:B≤old.indices 31:=by rw [last];exact baseRoom.trans (Nat.le_add_right _ _)
  obtain ⟨u,b,scan,hs,cost,tickets⟩:=tickets_after_measured_products bk src dir stamp room layout rad
  obtain ⟨c,openA,hc,prepared,lev,row,dim,levels,area,span,width,mem⟩:=measured_arena_entry product tickets npos unit rad
  let mid:=relocateState (originalPairSchedule side).length c
  let out:=relocateState (originalFeatureProducts side).length mid
  have comp:=execute_sequence _ _ _ _ _ _ _ scan hs openA
  have stop:Halted (sequenceProgram (originalPairSchedule side) openTaylorArena) mid:=halted_sequence _ _ _ hc
  have pre:AtlasInput bk feat old out:=prepared.restate rfl rfl
  refine ⟨seed,bk,feat,old,_,out,execute_sequence _ _ _ _ _ _ _ ex hf comp,halted_sequence _ _ _ stop,
    ?_,pre,lev,row,dim,levels,span,width,?_,?_⟩
  · change t+1+(u+1+20)≤_
    dsimp only [taylorSetupClock,k,E,B] at fee cost ⊢;omega
  · change c.indices 192100=_
    rw [area,tickets.endAddr,last]
  · intro z lo
    have lt:z<old.indices 31:=lo.trans_le room
    exact (congrFun mem z).trans ((tickets.frozen z lt).trans (fo z lo))
end NLARootBatch.MomentGeometry
end
