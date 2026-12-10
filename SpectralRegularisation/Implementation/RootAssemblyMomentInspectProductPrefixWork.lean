module

public import SpectralRegularisation.Implementation.RootAssemblyMomentProductSweepFramesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.MomentGeometry
variable {n d p floor start levels feat q base h j:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a s g:MachineState}
variable {book:StaticFeatureCache p floor start levels feat q side x R a}

theorem ProductSweepPrefix.after_rank_inspection (v:ProductSweepPrefix book base h j s)
    (mem:g.memory=s.memory)(ix:∀i,i∉rankIndexChanges → g.indices i=s.indices i)
    (rr:∀i,i∉rankRealChanges → g.registers i=s.registers i):ProductSweepPrefix book base h j g:=by
  have top:g.indices 31=s.indices 31:=ix 31 (by decide)
  have indices:∀i∈productControlPorts,i∉rankIndexChanges:=by decide +kernel
  have reals:∀i∈productControlReals,i∉rankRealChanges:=by decide +kernel
  refine ⟨(ix _ (by decide)).trans v.lev,(ix _ (by decide)).trans v.rank,(ix _ (by decide)).trans v.size,
    (ix _ (by decide)).trans v.total,(rr _ (by decide)).trans v.levelPower,
    fun i hi ne=>(ix _ (indices i hi)).trans (v.keep i hi ne),fun i hi ne=>(rr _ (reals i hi)).trans (v.keepR i hi ne),
    top.symm ▸ v.grown,top.symm ▸ v.next,fun z lo=>(congrFun mem _).trans (v.old z lo),?_⟩
  intro l lh r first prev
  exact (v.done l lh r first prev).copy top.ge (fun z _=>congrFun mem z)

theorem product_rank_mono (base k q h j:ℕ):productRankStart base k q h j≤productRankStart base k q h (j+1):=by
  unfold productRankStart productSlotAddress productSlotIndex
  gcongr
  omega
end NLARootBatch.MomentConstruction
end
