module

public import SpectralRegularisation.Implementation.RootBatchReferenceLoadedAtlasCoarseWork
public import SpectralRegularisation.Implementation.RootBatchReferenceNearColumnIdentityWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFullAtlasLayoutWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2600000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed NLABalancedRecoveryStageSequence
theorem run_occupied_atlas_with_ports {n d p floor top start T r s B E h:ℕ}{side:Bool}{x:Fin (n-d) → ℂ}{U:Fin (n-d) → Fin r → ℂ}
    {R:ℕ → ℕ → ℂ}{seed feat old a g:MachineState}{bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed}
    (ctx:AtlasInput bk feat old a)(live:AtlasCurrent a g)(pc:g.pc=0)(hl:h<T+1)(i:Fin (n-d))(first:FirstCellRank x h i)
    (ord:g.indices 190345=h)(pos:g.indices 190521=i.val)(dim:g.indices 190522=n-d):
    let k:=n-d
    let q:=r*s
    let I:=bk.record h hl i first
    let A:=a.indices 192100
    let D:=a.indices 192101
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    ∃t f,execute (atlasCoarseBody side) t g=some f ∧ Halted (atlasCoarseBody side) f ∧
      t≤(T+1-h)*(I.rows.length*ticketRowRate k top q+10)+99*Nat.clog 2 (top+1)+188 ∧ g.indices 31≤f.indices 31 ∧
      (∀z,coarseAtlasKept z → coarseFetchKeeps z → f.indices z=g.indices z) ∧ (∀z,z<A → f.memory z=g.memory z) ∧
      (∀z,z<g.indices 31 → ¬atlasCoarseTouch A D k q T h i.val z → f.memory z=g.memory z) ∧
      NearCoarsePorts f k q h i.val E I.rows.length I.cols.length I.rowPtr ∧
      ∀v,h≤v → v≤T → completeLevelMoment (s:=s) x U G h v i I.rows A D (128*(k:ℝ)^2*((2:ℝ)^p)⁻¹) f.memory:=by
  classical
  intro k q I A D G
  have dir:g.indices (gramDirectoryPort side)=seed.indices (gramDirectoryPort side):=
    (live.ix _ (by cases side <;>decide +kernel)).trans ctx.directory
  have addr:recordOf side g=descriptorAddress (seed.indices (gramDirectoryPort side)) k h i.val:=by
    simp only [recordOf,dir,dim,ord,pos,k]
  obtain ⟨w,rows,cols,rptr,invptr⟩:=copy_atlas_window I addr (bk.fits h hl i)
    (fun z low=>(live.freeze z (low.trans_le (ctx.topOld.trans ctx.oldLive))).trans (ctx.sourceWords z low))
  obtain ⟨t,b,go,hb,price,lhi,rank,cc,rr,iv,rowp,mem,fr,ix,re⟩:=fetch_atlas_coarse side x i R g pc w ord pos
  let b0:MachineState:={b with pc:=0}
  have current:AtlasCurrent a b0:=⟨fr.symm ▸ live.grow,fun z safe=>(ix z safe.2.1).trans (live.ix z safe),
    fun z low=>(congrFun mem z).trans (live.freeze z low)⟩
  obtain ⟨u,f,run,stop,fee,grow,fx,low,other,all⟩:=run_loaded_coarse ctx current rfl hl i first
    ((ix 190522 (by decide +kernel)).trans dim) lhi rank (cc.trans (congrArg List.length cols)) (rr.trans (congrArg List.length rows)) (iv.trans invptr)
  have cap:u≤(T+1-h)*(I.rows.length*ticketRowRate k top q+10)+15:=fee
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hb run,halted_sequence _ _ _ stop,?_,fr ▸ grow,fun z r s=>(fx z r).trans (ix z s),
    fun z before=>(low z before).trans (congrFun mem z),?_,?_,?_⟩
  · omega
  · intro z fit out;apply Eq.trans _ (congrFun mem z);apply other z (fr.symm ▸ fit)
    intro v hv vt touch;exact out ⟨v,hv,vt,touch⟩
  · have preserved(z:ℕ)(aa:coarseAtlasKept z)(bb:coarseFetchKeeps z)(cc:allAtlasKept z):f.indices z=a.indices z:=
      (fx z aa).trans ((ix z bb).trans (live.ix z cc))
    exact ⟨(preserved _ (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ctx.dimension,
      (preserved _ (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ctx.featureWidth,
      (fx _ (by decide +kernel)).trans lhi,(fx _ (by decide +kernel)).trans rank,
      (preserved _ (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ctx.prodBase,
      (preserved _ (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ctx.prodStride,
      (fx _ (by decide +kernel)).trans (rr.trans (congrArg List.length rows)),
      (fx _ (by decide +kernel)).trans (cc.trans (congrArg List.length cols)),(fx _ (by decide +kernel)).trans (rowp.trans rptr)⟩
  · exact all
end NLARootBatch.MomentGeometry
end
