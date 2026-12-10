module

public import SpectralRegularisation.Implementation.RootAssemblyMomentProductSweepDataWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.MomentGeometry
variable {n d p floor start levels feat q base h:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a s f:MachineState}
variable {book:StaticFeatureCache p floor start levels feat q side x R a} {j:Fin (n-d)}
structure ProductRankEffect (book:StaticFeatureCache p floor start levels feat q side x R a)(base h:ℕ)(hl:h<levels)(j:Fin (n-d))(s f:MachineState):Prop where
  grow:s.indices 31≤f.indices 31
  before:f.indices 31≤productRankStart base (n-d) q h (j.val+1)
  past:∀z,z<s.indices 31 → f.memory z=s.memory z
  ix:∀i∈productControlPorts,i∉[191110,191111,191112] → f.indices i=s.indices i
  reals:∀i∈productControlReals,f.registers i=s.registers i
  computed:∀first:FirstCellRank x h j,ComputedColumns p floor (descriptorAddress book.directory (n-d) h j.val)
    base q h q j (book.record h hl j first) (book.vector h j) f

theorem ProductRankEffect.transfer {hl:h<levels}{g:MachineState}(w:ProductRankEffect book base h hl j s f)
    (idx:g.indices=f.indices)(reg:g.registers=f.registers)(mem:g.memory=f.memory):
    ProductRankEffect book base h hl j s g:=by
  refine ⟨(congrFun idx 31).symm ▸ w.grow,(congrFun idx 31).symm ▸ w.before,?_,?_,?_,?_⟩
  · intro z lt;exact (congrFun mem z).trans (w.past _ lt)
  · intro i hi void;exact (congrFun idx i).trans (w.ix i hi void)
  · intro i hi;exact (congrFun reg i).trans (w.reals i hi)
  · intro first;exact (w.computed first).copy (congrFun idx 31).ge (fun z _=>congrFun mem z)

theorem rank_effect_after_read {hl:h<levels}{g:MachineState}(w:ProductRankEffect book base h hl j g f)
    (front:g.indices 31=s.indices 31)(original:g.memory=s.memory)
    (idx:∀i∈productControlPorts,g.indices i=s.indices i)(re:∀i∈productControlReals,g.registers i=s.registers i):
    ProductRankEffect book base h hl j s f:=by
  refine ⟨front ▸ w.grow,w.before,?_,?_,?_,w.computed⟩
  · intro z lo;exact (w.past _ (front.symm ▸ lo)).trans (congrFun original z)
  · intro i hi ne;exact (w.ix _ hi ne).trans (idx _ hi)
  · intro i hi;exact (w.reals _ hi).trans (re _ hi)

theorem advance_product_prefix {hl:h<levels}{g:MachineState}(hist:ProductSweepPrefix book base h j.val s)
    (step:ProductRankEffect book base h hl j s f)(pos:g.indices 190521=j.val+1)
    (ix:∀i,i≠190521 → i≠190529 → g.indices i=f.indices i)(rr:g.registers=f.registers)(mem:g.memory=f.memory):
    ProductSweepPrefix book base h (j.val+1) g:=by
  have head:g.indices 31=f.indices 31:=ix 31 (by decide) (by decide)
  have gain:s.indices 31≤g.indices 31:=step.grow.trans head.ge
  have past:∀i,i<s.indices 31 → g.memory i=s.memory i:=fun i hi=>(congrFun mem i).trans (step.past i hi)
  refine ⟨(ix _ (by decide) (by decide)).trans ((step.ix _ (by decide) (by decide)).trans hist.lev),pos,
    (ix _ (by decide) (by decide)).trans ((step.ix _ (by decide) (by decide)).trans hist.size),
    (ix _ (by decide) (by decide)).trans ((step.ix _ (by decide) (by decide)).trans hist.total),
    (congrFun rr _).trans ((step.reals _ (by decide)).trans hist.levelPower),?_,?_,hist.grown.trans gain,
    head.symm ▸ step.before,fun z lo=>(past z (lo.trans_le hist.grown)).trans (hist.old z lo),?_⟩
  · intro i hi void
    have no:∀i∈productControlPorts,i∉[190345,190521,191110,191111,191112] → i≠190521 ∧ i≠190529 ∧ i∉[191110,191111,191112]:=by decide +kernel
    obtain ⟨v,w,u⟩:=no i hi void
    exact (ix i v w).trans ((step.ix i hi u).trans (hist.keep i hi void))
  · intro i hi ne;exact (congrFun rr i).trans ((step.reals i hi).trans (hist.keepR i hi ne))
  · intro l ll k first prev
    by_cases finish:l=h ∧ k=j
    · obtain ⟨rfl,rfl⟩:=finish;exact (step.computed first).copy head.ge (fun z _=>congrFun mem z)
    · have earlier:l<h ∨ l=h ∧ k.val<j.val:=by
        rcases prev with old|⟨eq,le⟩
        · exact Or.inl old
        · right;refine ⟨eq,?_⟩
          have ne:k.val≠j.val:=fun same=>finish ⟨eq,Fin.ext same⟩
          omega
      exact (hist.done l ll k first earlier).copy gain past
end NLARootBatch.MomentConstruction
end
