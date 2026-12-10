module

public import SpectralRegularisation.Implementation.RootAssemblyMomentRunProductRankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence NLANaturalIndexCode
open scoped BigOperators
variable {n d p floor start levels feat q base:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a:MachineState}
noncomputable def productRankBill (book:StaticFeatureCache p floor start levels feat q side x R a)(base h j:ℕ):ℕ:=
  if hl:h<levels then if hj:j<n-d then 40+conditionalFeatureTime book base h hl ⟨j,hj⟩ else 0 else 0

theorem all_feature_products (book:StaticFeatureCache p floor start levels feat q side x R a)
    (lay:ProductLayout base feat (n-d) q levels a)(controls:ProductCacheControls n d p start a)
    (lev:a.indices 190345=0)(rank:a.indices 190521=0)(size:a.indices 190522=n-d)(tot:a.indices 190524=levels)
    (one:a.registers 190368=1)(fresh:a.indices 31≤base):
    ∃t f,execute (allSpatialProducts side) t {a with pc:=0}=some f ∧ Halted (allSpatialProducts side) f ∧
        t≤(∑h∈Finset.range levels,((∑j∈Finset.range (n-d),(productRankBill book base h j+2))+9))+4 ∧
        f.indices 31=productSlabEnd base (n-d) q levels ∧
        (∀z,z<a.indices 31 → f.memory z=a.memory z) ∧
        ∀h(hl:h<levels)(j:Fin (n-d))(first:FirstCellRank x h j),
          ComputedColumns p floor (descriptorAddress book.directory (n-d) h j.val) base q h q j
             (book.record h hl j first) (book.vector h j) f:=by
  let I:=ProductSweepPrefix book base
  have perms(u v:ℕ)(s:MachineState)(w:I u v s):=And.intro w.lev (And.intro w.rank (And.intro w.size w.total))
  have step(u v:ℕ)(s:MachineState)(hu:u<levels)(hv:v<n-d)(w:I u v s):
      ∃t f,execute (productRankStep side) t {s with pc:=0}=some f ∧ Halted (productRankStep side) f ∧
            t≤productRankBill book base u v ∧ I u (v+1) f:=by
    obtain ⟨t,f,go,hh,bill,nxt⟩:=run_product_rank book ⟨v,hv⟩ hu lay controls w
    exact ⟨t,f,go,hh,by simpa [productRankBill,hu,hv] using bill,nxt⟩
  obtain ⟨u,g,ex,hh,paid,last⟩:=run_indexed_spatial_sweep (productRankStep side) (n-d) levels I (productRankBill book base)
    (fun _ _ _ pc w=>w.pc pc) perms step (fun _ _ _ w=>product_prefix_next_level w) a
    (product_prefix_initial book lev rank size tot one fresh)
  let g0:MachineState:={g with pc:=0}
  obtain ⟨finish,hf,front,mem,_,_⟩:=finish_product_slab g0 rfl
  let f:=relocateState (productSweep side).length (run finishProductSlab g0)
  have endp:f.indices 31=productSlabEnd base (n-d) q levels:=
    front.trans ((last.keep _ (by decide) (by decide)).trans lay.endAddress)
  have grown:g.indices 31≤f.indices 31:=by
    rw [endp];simpa [productRankStart,productSlotAddress,productSlotIndex,productSlabEnd] using last.next
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ ex hh finish,halted_sequence _ _ _ hf,?_,endp,?_,?_⟩
  · change u+1+2≤_ ;omega
  · intro z lo;exact (congrFun mem z).trans (last.old z lo)
  · intro h hl j first
    exact (last.done h hl j first (Or.inl hl)).copy grown (fun z _=>congrFun mem z)
end NLARootBatch.MomentConstruction
end
