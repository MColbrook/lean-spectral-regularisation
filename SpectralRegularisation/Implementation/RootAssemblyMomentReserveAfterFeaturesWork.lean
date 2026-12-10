module

public import SpectralRegularisation.Implementation.RootAssemblyMomentReserveProductGridWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentProductSweepFramesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFillFeatureSlabWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootBatch.MomentGeometry
variable {n d p floor top start T r s B E:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{U:Fin (n-d)→Fin r→ℂ}{R:ℕ→ℕ→ℂ}{a g:MachineState}
theorem reserve_after_features
    (bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R a)
    (ran:FeaturePrefix bk (T+1) 0 g)(endp:E=B+featureSlabSize T (n-d) (r*s))(controls:ProductCacheControls n d p start a):
    ∃f,execute reserveProductGrid 20 {g with pc:=0}=some f ∧ Halted reserveProductGrid f ∧
      ProductLayout E B (n-d) (r*s) (T+1) f ∧ ProductCacheControls n d p start f ∧
      f.indices 31=E ∧ f.memory=g.memory ∧ f.indices (gramDirectoryPort side)=a.indices (gramDirectoryPort side) ∧
      f.indices 190345=0 ∧ f.indices 190521=0 ∧ f.indices 190522=n-d ∧ f.indices 190524=T+1 ∧ f.registers 190368=1:=by
  let g0:MachineState:={g with pc:=0}
  have qval:g0.indices 192302=r*s:=(ran.ix _ (by decide +kernel) (by decide)).trans bk.input.q
  have Fval:g0.indices 192300=B:=(ran.ix _ (by decide +kernel) (by decide)).trans bk.input.slab
  have fit:B+2*(((T+1)*(n-d))*(n-d)*(r*s))≤g0.indices 31:=by
    change _≤g.indices 31;rw [ran.frontier,endp];rfl
  obtain ⟨f,ex,hh,layout,front,mem,lev,rank,dim,height,one,idx,reals⟩:=reserve_product_grid g0 rfl (n-d) (r*s) (T+1) B
    ran.count ran.total qval Fval fit
  have allIdx(i:ℕ)(s1:i∉[190345,190521,191111])(s2:i∉allocateProductSlab.map destination)
      (s3:featureRankIxKept i)(s4:i≠190345):f.indices i=a.indices i:=(idx i s1 s2).trans (ran.ix i s3 s4)
  have allRe(i:ℕ)(s1:i≠190368)(s2:featureRankReKept i):f.registers i=a.registers i:=(reals i s1).trans (ran.reals i s2 s1)
  have runFront:g0.indices 31=E:=ran.frontier
  refine ⟨f,ex,hh,runFront ▸ layout,?_,front.trans runFront,mem,?_,lev,rank,dim,height,one⟩
  · exact ⟨(allIdx _ (by decide) (by decide) (by decide +kernel) (by decide)).trans controls.dim,
     (allIdx _ (by decide) (by decide) (by decide +kernel) (by decide)).trans controls.stride,
     (allIdx _ (by decide) (by decide) (by decide +kernel) (by decide)).trans controls.startAddr,
     (allIdx _ (by decide) (by decide) (by decide +kernel) (by decide)).trans controls.depth,
     (allIdx _ (by decide) (by decide) (by decide +kernel) (by decide)).trans controls.leaves,
     (allIdx _ (by decide) (by decide) (by decide +kernel) (by decide)).trans controls.bits,
     (allRe _ (by decide) (by decide +kernel)).trans controls.mesh,(allRe _ (by decide) (by decide +kernel)).trans controls.shift,
     (allRe _ (by decide) (by decide +kernel)).trans controls.radix⟩
  · cases side <;>exact allIdx _ (by decide) (by decide) (by decide +kernel) (by decide)
end NLARootBatch.MomentConstruction
end
