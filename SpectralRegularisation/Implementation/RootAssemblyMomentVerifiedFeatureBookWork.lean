module

public import SpectralRegularisation.Implementation.RootAssemblyMomentProductSweepDataWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFillFeatureSlabWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSourceFeatureUnitWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.MomentGeometry
variable {n d p floor top start T r s B E:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{U:Fin (n-d)→Fin r→ℂ}{R:ℕ→ℕ→ℂ}{a g f:MachineState}

def feature_cache_from_executed_slab
    (bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R a)
    (ran:FeaturePrefix bk (T+1) 0 g)(same:f.memory=g.memory)(live:E≤f.indices 31)
    (endp:E=B+featureSlabSize T (n-d) (r*s))(dir:f.indices (gramDirectoryPort side)=a.indices (gramDirectoryPort side))
    (norm:∀i,‖x i‖≤2)(unit:∀c, (∑i:Fin (n-d),Complex.normSq (U i c))≤1):
    StaticFeatureCache p floor start (T+1) B (r*s) side x R f:=by
  let give h (hh:h<T+1) (j:Fin (n-d)) (first:FirstCellRank x h j):=
    (bk.record h hh j first).change_memory (bk.upper.trans (bk.room.trans live))
      (fun z lt=>(congrFun same _).trans (ran.frozen _ (by have:=bk.fits h hh j;have:=bk.upper;omega)))
      (fun z _ lt=>(congrFun same _).trans (ran.frozen z (lt.trans_le bk.upper)))
  refine ⟨norm,?_,fun h hh=>(bk.levelsFit h hh).trans (bk.room.trans live),_,dir,give,
    (fun h j beta i=>NLAPolynomialDegree.readComplex f.memory (fSlot B (n-d) (r*s) h j.val) (i*(r*s)+beta)),?_,?_,?_⟩
  · intro h hh;apply (bk.tables h hh).transport
    intro z _ lt;exact (congrFun same _).trans (ran.frozen z (lt.trans_le (bk.levelsFit h hh)))
  · intro h hh j first;have width:=ordinal_width_bound (bk.record h hh j first).cols (bk.record h hh j first).uniqueC
    exact (feature_slab_room (by omega : h≤T) j.isLt width B).trans (endp ▸ live)
  · intros;rfl
  · intro h hh j first beta valid i hi
    have sp:0<s:=by
      by_contra bad
      have zs:s=0:=by omega
      simp [zs] at valid
    let c:Fin r:=⟨beta/s,(Nat.div_lt_iff_lt_mul sp).mpr valid⟩
    let e:Fin s:=⟨beta % s,Nat.mod_lt beta sp⟩
    have id:(i*r+c.val)*s+e.val=i*(r*s)+beta:=by
      dsimp only [c,e];rw [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc,Nat.div_add_mod']
    have raw:=ran.computed h hh j first (Or.inl hh) i hi c e
    change ‖NLAPolynomialDegree.readComplex f.memory (featureSlabSlot B (n-d) (r*s) h j.val) (i*(r*s)+beta)‖≤2
    rw [same,←id,raw]
    exact (source_feature_unit x U h (sortedRankCell x h j) c e.val _ (unit c)).trans (by norm_num)
end NLARootBatch.MomentConstruction
end
