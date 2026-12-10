module

public import SpectralRegularisation.Implementation.RootBatchProtectedThinDescriptorFrameWork
public import SpectralRegularisation.Implementation.RootBatchProtectedGroupAllocationWork
public import SpectralRegularisation.Implementation.RootBatchReadyRootInputFromAcceptedLogWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
 NLARootBatch.PrecisionGroups NLARootBatch.MomentConstruction NLAIndividualReferenceSelector NLARootIndividualReference NLARootLocalStagePotential
 NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver NLAResolventTrueVectors NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.FinalQ NLARootBatch.FactoredPerturbation
open scoped Matrix.Norms.L2Operator
open NLARootBatch.ExactHead NLARootBatch.TriangularPreparation
theorem accepted_group_static_descriptor_frame {p:Parameters}{A base:CMatrix p.n}{j k G K d:ℕ}{ref ready sel s:MachineState}
    (obs:RoundObservation p A base j ref ready sel)(flag:sel.indices 114016=2)(pc:s.pc=0)
    (book:LoggedReference p k G (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) s)
    (bases:BasesBeforeLog p.n G s)(size:k+1≤p.n)(fuel:k≤T p)(within:k≤K)(limit:s.indices 107710=K)
    (Q R U V:CMatrix p.n)(q:Bool→ℕ→ℕ)(raw:Bool→ℕ→ℕ→ℂ):
    let X:=physicalX p.n ref
    let W:=physicalW p.n ref
    let vals:=physicalValues p.n ref
    let head:=storedTerm p.n G s.memory
    let B:=currentMatrix (X*(diagonal vals+coord head)*W) X W (recordBase p.n G 1) k s.memory
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let levels:=orderedLevel lv
    let start:=recordBase p.n G (K+1)
    let finish:=start+4*(p.n*p.n)
    ‖B‖≤2 → G0 p≤‖B.charpoly.discr‖ → (∀i,((2:ℝ)^(starterEvaluationBits p+k*(60*p.L)))⁻¹≤‖B.charpoly.eval (vals i)‖) →
    CachedReferenceFactors lv X W s Q R U V q raw → ReferenceHeadView lv X W vals (fun side=>if side then V else R) d (s.indices 180013) s → SignGroupDirectory levels s →
    s.indices 120002+2*p.n*p.n≤start → s.indices 120003+2*p.n*p.n≤start → s.indices 120004+2*p.n≤start →
    finish≤s.indices 114003 → finish≤s.indices 114352 → finish≤s.indices 180013 → finish≤s.indices 183040 →
    (∀side,finish≤s.indices (trianglePort side) ∧ s.indices (trianglePort side)+2*(p.n*p.n)≤s.indices 183040) →
    ∃ (t v r l:ℕ) (f:MachineState) (D:SourceData p.n r l),execute currentGroupsAndSource (t+1+v) s=some (relocateState sourceAndSave.length f) ∧ Halted currentGroupsAndSource (relocateState sourceAndSave.length f) ∧
      t≤10000*(p.n+1)*(k+2)^2+15 ∧ v≤12*p.n*(r+l)+64+8000013*p.n*(p.L+1)*(k+2)^2+7*retainedGroupKeys.length ∧
      0<r ∧ r≤k+1 ∧ 0<l ∧ l≤k+1 ∧ D.B=B ∧ D.X₀=X ∧ D.W₀=W ∧ D.eigenvals=vals ∧ D.H=H p ∧
      ReachedGroupSources (p:=p) D finish ready f ∧ ReferenceFactorDirectory lv D.X₀ D.W₀ f Q R U V q raw ∧
      (∀side,tailAddress side f+21≤f.indices 183049) ∧ s.indices 31≤f.indices 31 ∧ OrdinaryGrowingSource D k G f ∧
      ReferenceHeadView lv D.X₀ D.W₀ D.eigenvals (fun side=>if side then V else R) d (f.indices 180013) f ∧
      f.indices 31≤s.indices 31+500*(p.n+1)*(k+2)+2*(groupCount levels*(200*(p.n+1)^2)) ∧
      (∀i∈persistentHeadPorts,f.indices i=s.indices i) ∧
      (∀x,s.indices 183040≤x → x<s.indices 31 → (∀(side:Bool)(g:Fin (groupCount levels)) i,isThinOffset i →
       x≠(if side then s.indices 183041 else s.indices 183040)+21*g.val+i) → f.memory x=s.memory x) ∧
      (∀i∈[180012,180013,183040,183041,183049],f.indices i=s.indices i) ∧ (∀x,x<start → f.memory x=s.memory x) ∧ (∀x,s.indices 183049≤x → x<s.indices 31 → f.memory x=s.memory x) ∧ ∀x,finish≤x → x<s.indices 183040 → f.memory x=s.memory x:=by
  intro X W vals seed B lv levels start finish norm disc poles factors head dirs oldX oldW oldZ normLow sortedLow dirLow descLow dense
  obtain ⟨t,r,l,a,D,run,hb,first,cap,rp,rw0,lp,lw,db,dx,dw,dl,dh,scene,up,prev,rlo,llo,flo,index0,base0⟩:=
    bounded_growing_source_with_ranges obs flag s pc book size fuel norm disc poles
  let b:MachineState:={a with pc:=0}
  have idx(i:ℕ)(hi:i∈growingCachePorts):b.indices i=s.indices i:=index0 i hi
  have grow(i:ℕ)(hi:i∈growingReferencePorts):b.indices i=s.indices i:=base0 i hi
  have hp(i:ℕ)(hi:i∈persistentHeadPorts):b.indices i=s.indices i:=source_keeps_head_reads run i hi
  have factPort(i:ℕ)(hi:i∈factorCachePorts):b.indices i=s.indices i:=by
    apply idx; simp only [factorCachePorts,List.mem_cons,List.not_mem_nil,or_false] at hi;rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide
  have carry:CachedReferenceFactors lv D.X₀ D.W₀ b Q R U V q raw:=by
    rw [dx,dw];exact cached_factors_after_prefix factors factPort up prev
  have dirPtr:=idx 180013 (by decide)
  have headB:ReferenceHeadView lv D.X₀ D.W₀ D.eigenvals (fun side=>if side then V else R) d (b.indices 180013) b:=by
    rw [dirPtr,dx,dw,dl];exact head.move up prev hp
  have sb:OrdinaryGrowingSource D k G b:=
    ⟨⟨scene.ref.dim,scene.ref.n0,scene.ref.count,scene.ref.records,scene.ref.precision,scene.ref.logLive,scene.ref.nodeLive,scene.ref.xLive,
       scene.ref.yLive,scene.ref.XLive,scene.ref.WLive,scene.ref.xview,scene.ref.wview,scene.ref.nodes,scene.ref.original⟩,scene.ranks,
       ⟨scene.stored.nodes,scene.stored.q,scene.stored.f,scene.stored.leftFactor,scene.stored.x,scene.stored.w⟩,scene.live,scene.mat⟩
  have bb:BasesBeforeLog p.n G b:=⟨by rw [idx 120002 (by decide)];exact bases.right,
    by rw [idx 120003 (by decide)];exact bases.left,by rw [grow 131141 (by decide)];exact bases.nodes⟩
  have dir:=dirs.retain (idx 180012 (by decide)) dirPtr up prev
  have ceiling:s.indices 183049≤s.indices 31:=by simpa [atFactorDimension] using factors.frontier
  have lo:finish≤s.indices 31:=by
    have x:=factors.tailLives false
    change s.indices 183040+21*s.indices 180012+21≤s.indices 183049 at x
    omega
  have tri(side:Bool):b.indices (trianglePort side)=s.indices (trianglePort side):=hp _ (by cases side <;> decide)
  obtain ⟨v,f,ex,hf,rate,group,factorsF,tail,growth,current,headF,hold,stable,mem⟩:=
    live_source_and_heads_after_refresh obs flag D dw rw0 lw (rw0.trans size) (lw.trans size) (s:=b) rfl sb.ref.dim sb.ref.records
      ((idx _ (by decide)).trans limit) sb bb within Q R U V q raw carry headB dir
      (by rwa [idx 120002 (by decide)]) (by rwa [idx 120003 (by decide)]) (by rwa [idx 120004 (by decide)])
      (by rwa [idx 114003 (by decide)]) (by rwa [idx 114352 (by decide)]) (by rwa [dirPtr]) (by rwa [idx 183040 (by decide)])
      (lo.trans rlo) (lo.trans llo) (by rw [idx 183049 (by decide)];exact ceiling.trans flo)
      (fun side=>by rw [tri,idx 183040 (by decide)];exact dense side)
  have nb:NumeratorInputs D (b.indices 31) b:=⟨sb.ranks.1,sb.ranks.2,sb.live.q,sb.live.leftFactor,sb.stored.q,sb.stored.leftFactor⟩
  have full:=protected_group_allocation obs flag D dw rw0 lw (rw0.trans size) (lw.trans size) (s:=b) rfl sb.ref.dim sb.ref.records
    ((idx _ (by decide)).trans limit) nb Q R U V q raw carry headB.source dir
    (by rwa [idx 120002 (by decide)]) (by rwa [idx 120003 (by decide)]) (by rwa [idx 120004 (by decide)])
    (by rwa [idx 114003 (by decide)]) (by rwa [idx 114352 (by decide)]) (by rwa [dirPtr]) (by rwa [idx 183040 (by decide)])
    (lo.trans rlo) (lo.trans llo) ex hf
  have frame:=protected_thin_descriptor_frame obs flag D dw rw0 lw (rw0.trans size) (lw.trans size) (s:=b) rfl sb.ref.dim sb.ref.records
    ((idx _ (by decide)).trans limit) nb Q R U V q raw carry headB.source dir
    (by rwa [idx 120002 (by decide)]) (by rwa [idx 120003 (by decide)]) (by rwa [idx 120004 (by decide)])
    (by rwa [idx 114003 (by decide)]) (by rwa [idx 114352 (by decide)]) (by rwa [dirPtr]) (by rwa [idx 183040 (by decide)])
    (lo.trans rlo) (lo.trans llo) ex hf
  have mask(x:ℕ)(startAt:s.indices 183040≤x)(lt:x<s.indices 31)(clear:∀(side:Bool)(g:Fin (groupCount levels)) i,isThinOffset i →
       x≠(if side then s.indices 183041 else s.indices 183040)+21*g.val+i):f.memory x=s.memory x:=by
    apply (frame x (by rwa [idx 183040 (by decide)]) (lt.trans_le up) ?_).trans (prev x lt)
    intro side gr i hi;rw [idx 183040 (by decide),idx 183041 (by decide)];exact clear side gr i hi
  have space:f.indices 31≤s.indices 31+500*(p.n+1)*(k+2)+2*(groupCount levels*(200*(p.n+1)^2)):=by
    change f.indices 31≤a.indices 31+_ at full
    exact full.trans (Nat.add_le_add_right cap _)
  have oldPort(i:ℕ)(hi:i∈persistentHeadPorts):f.indices i=s.indices i:=by
    have old':f.indices i=b.indices i:=by
      simp only [persistentHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact (hold _ (by decide)).1 | exact stable _ (by decide) (by decide)
    exact old'.trans (hp i hi)
  have fr:finish≤s.indices 183049:=by
    have x:=factors.tailLives false
    change s.indices 183040+21*s.indices 180012+21≤s.indices 183049 at x
    omega
  refine ⟨t,v,r,l,f,D,execute_sequence _ _ _ _ _ _ _ run hb ex,halted_sequence _ _ _ hf,first,rate,rp,rw0,lp,lw,db,dx,dw,dl,dh,
    group,factorsF,tail,up.trans growth,current,headF,space,oldPort,mask,?_,?_,?_,?_⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact (stable _ (by decide) (by decide)).trans (idx _ (by decide))
  · intro x hx
    have hsf:start≤finish:=by dsimp [finish];omega
    have top:x<s.indices 31:=(hx.trans_le hsf).trans_le lo
    have target:x<b.indices 183040:=by rw [idx 183040 (by decide)];exact (hx.trans_le hsf).trans_le descLow
    exact (mem x (top.trans_le up) (Or.inl hx) (Or.inl target)).trans (prev x top)
  · intro x hx bound
    exact (mem x (bound.trans_le up) (Or.inr (fr.trans hx)) (Or.inr (by rwa [idx 183049 (by decide)]))).trans (prev x bound)
  · intro x hx ht
    have startTop:s.indices 183040≤s.indices 31:=by
      have tt:=factors.tailLives false
      change s.indices 183040+21*s.indices 180012+21≤s.indices 183049 at tt
      omega
    have orig:=ht.trans_le startTop
    exact (mem x (orig.trans_le up) (Or.inr hx) (Or.inl (by rwa [idx 183040 (by decide)]))).trans (prev x orig)
end NLARootBatch.ReferenceStarter
end
