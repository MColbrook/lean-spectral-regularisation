module

public import SpectralRegularisation.Implementation.RootAssemblyMomentAddressedCellProductsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentProductRankEffectWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentProductSweepFramesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.MomentGeometry
variable {n d p floor start levels feat q base h:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a s:MachineState}
theorem occupied_feature_products (book:StaticFeatureCache p floor start levels feat q side x R a)
    (j:Fin (n-d))(hl:h<levels)(first:FirstCellRank x h j)(pc:s.pc=0)
    (lay:ProductLayout base feat (n-d) q levels a)(controls:ProductCacheControls n d p start a)
    (w:ProductSweepPrefix book base h j.val s):
    ∃t f, execute (cellProducts side) t s=some f ∧ Halted (cellProducts side) f ∧
      t≤q*(columnLoopBill (n-d) q levels base (book.record h hl j first).rows.length (book.record h hl j first).cols.length
          (momentPackingBits n p)+2)+3 ∧ ProductRankEffect book base h hl j s f:=by
  let wr:=book.record h hl j first
  have floorLive:floor≤a.indices 31:=wr.invLow.trans ((Nat.le_add_right _ _).trans wr.invEnd)
  let atS:=wr.change_memory w.grown (fun i hi=>w.old _ (by have r:=wr.packed.record;omega)) (fun z _ hi=>w.old z hi)
  have ptr:recordOf side s=descriptorAddress book.directory (n-d) h j.val:=by
    have same:s.indices (gramDirectoryPort side)=a.indices (gramDirectoryPort side):=by
      cases side <;>exact w.keep _ (by decide) (by decide)
    unfold recordOf;rw [same,book.sameDirectory,w.size,w.lev,w.rank]
  have ls:ProductLayout base feat (n-d) q levels s:=
    ⟨(w.keep _ (by decide) (by decide)).trans lay.start,(w.keep _ (by decide) (by decide)).trans lay.stride,
     (w.keep _ (by decide) (by decide)).trans lay.dim,(w.keep _ (by decide) (by decide)).trans lay.width,
     (w.keep _ (by decide) (by decide)).trans lay.Fstart,(w.keep _ (by decide) (by decide)).trans lay.Fwidth,
     (w.keep _ (by decide) (by decide)).trans lay.endAddress,lay.staticData⟩
  have words:∀beta,beta<q → ∀i,i<wr.cols.length →
      NLAPolynomialDegree.readComplex s.memory (fSlot feat (n-d) q h j.val) (i*q+beta)=book.vector h j beta i:=by
    intro beta hb i hi
    have live:=book.featureLive h hl j first
    change fSlot feat (n-d) q h j.val+2*(wr.cols.length*q)≤a.indices 31 at live
    have mult:=Nat.mul_le_mul_right q hi;rw [Nat.succ_mul] at mult
    apply Eq.trans _ (book.featureRead h hl j first beta hb i hi)
    apply NLARootBatch.ReferenceTransport.pair_preserved <;>apply w.old <;>omega
  obtain ⟨t,f,ex,hh,bill,v⟩:=run_addressed_cell_products side j s pc _ ptr atS ls hl w.lev w.rank
    ((w.keep _ (by decide) (by decide)).trans controls.bits)
    ((w.keepR _ (by decide) (by decide)).trans controls.mesh) ((w.keepR _ (by decide) (by decide)).trans controls.shift)
    ((w.keepR _ (by decide) (by decide)).trans controls.radix) ((book.featureLive h hl j first).trans w.grown)
    (book.vector h j) words (book.featureNorm h hl j first) w.next
  refine ⟨_,_,ex,hh,bill,v.grown,?_,v.original,?_,v.reg,?_⟩
  · rw [←product_rank_next];exact v.pointer
  · intro i hi outside
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
    exact v.idx i hi outside.1 outside.2.1 outside.2.2
  · intro first';exact ⟨v.done.values,v.done.live⟩
end NLARootBatch.MomentConstruction
end
