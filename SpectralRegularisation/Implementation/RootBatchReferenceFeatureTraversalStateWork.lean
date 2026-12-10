module

public import SpectralRegularisation.Implementation.RootBatchReferenceExecutedFeatureRankWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialSweepRadixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
structure FeatureSnapshot {n d p floor top start levels r s B E:ℕ} (side:Bool)
    (x:Fin (n-d)→ℂ) (U:Fin (n-d)→Fin r→ℂ) (R:ℕ→ℕ→ℂ) (a:MachineState) where
  input:FeatureFamily side x U s B E a
  upper:top≤B
  room:B≤E
  stride:a.indices 190492=levelStorageWords (n-d)
  base:a.indices 190491=start
  depth:a.indices 190425=Nat.clog 2 (n-d+1)
  leaves:a.indices 190365=2^Nat.clog 2 (n-d+1)
  levelsFit:∀ h,h<levels → start+h*levelStorageWords (n-d)+levelStorageWords (n-d)≤B
  tables:∀ h,h<levels → StoredSpatialLevel x h (start+h*levelStorageWords (n-d)) a.memory
  fits:∀ h,h<levels → ∀ j:Fin (n-d),descriptorAddress (a.indices (gramDirectoryPort side)) (n-d) h j.val+12≤top
  record:∀ h,h<levels → ∀ j:Fin (n-d),FirstCellRank x h j → PublishedWindow p floor
    (descriptorAddress (a.indices (gramDirectoryPort side)) (n-d) h j.val) top x h j R a.memory

def featureEarlier (h row g i:ℕ):Prop:=g<h ∨ (g=h ∧ i<row)

structure FeaturePrefix {n d p floor top start levels r s B E:ℕ} {side:Bool}
    {x:Fin (n-d)→ℂ} {U:Fin (n-d)→Fin r→ℂ} {R:ℕ→ℕ→ℂ} {a:MachineState}
    (book:@FeatureSnapshot n d p floor top start levels r s B E side x U R a)
    (h row:ℕ) (g:MachineState):Prop where
  level:g.indices 190345=h
  cursor:g.indices 190521=row
  count:g.indices 190522=n-d
  total:g.indices 190524=levels
  radix:g.registers 190368=(2:ℝ)^h
  frontier:g.indices 31=E
  ix:∀ j,featureRankIxKept j → j≠190345 → g.indices j=a.indices j
  reals:∀ j,featureRankReKept j → j≠190368 → g.registers j=a.registers j
  frozen:∀ z,z<B → g.memory z=a.memory z
  computed:∀ h' (hy:h'<levels) (j:Fin (n-d)) (first:FirstCellRank x h' j),featureEarlier h row h' j.val →
    ∀ i (il:i<(book.record h' hy j first).cols.length) (c:Fin r) (e:Fin s),
      NLAPolynomialDegree.readComplex g.memory (featureSlabSlot B (n-d) (r*s) h' j.val) ((i*r+c.val)*s+e.val)=
      cellFeature x U h' (sortedRankCell x h' j) c e.val (book.record h' hy j first).cols[i]

theorem feature_prefix_pc {n d p floor top start levels r s B E h j:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
    {U:Fin (n-d)→Fin r→ℂ} {R:ℕ→ℕ→ℂ} {a g:MachineState}
    {book:@FeatureSnapshot n d p floor top start levels r s B E side x U R a}
    (v:FeaturePrefix book h j g) (pc:ℕ): FeaturePrefix book h j {g with pc:=pc}:=
  ⟨v.level,v.cursor,v.count,v.total,v.radix,v.frontier,v.ix,v.reals,v.frozen,v.computed⟩

theorem feature_prefix_next {n d p floor top start levels r s B E h:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
    {U:Fin (n-d)→Fin r→ℂ} {R:ℕ→ℕ→ℂ} {a g:MachineState}
    {book:@FeatureSnapshot n d p floor top start levels r s B E side x U R a}
    (v:FeaturePrefix book h (n-d) g):FeaturePrefix book (h+1) 0 (spatialNextState g):=by
  obtain ⟨_,_,reset,level,rad,mem,ix,reals⟩:=advance_spatial_level g
  refine ⟨level.trans (congrArg (·+1) v.level),reset,(ix _ (by decide)).trans v.count,(ix _ (by decide)).trans v.total,
    by rw [rad,v.radix,pow_succ,mul_comm],(ix _ (by decide)).trans v.frontier,?_,?_,?_,?_⟩
  · intro q kept other;exact (ix q (by have a:=kept.2.2.1;have b:=kept.2.2.2;simp;tauto)).trans (v.ix q kept other)
  · intro q kept other;exact (reals q other).trans (v.reals q kept other)
  · intro z bound;exact (congrFun mem z).trans (v.frozen z bound)
  · intro h' hl j first old
    rw [mem];apply v.computed h' hl j first
    unfold featureEarlier at old ⊢
    have bound:=j.isLt
    omega
end NLARootBatch.MomentGeometry
end
