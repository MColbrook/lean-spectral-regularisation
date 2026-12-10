module

public import SpectralRegularisation.Implementation.RootAssemblyMomentProductColumnHistoryWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentPrepareSpatialRankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.MomentGeometry
open scoped BigOperators
structure StaticFeatureCache {n d:ℕ}(p floor start levels feat q:ℕ)(side:Bool)(x:Fin (n-d)→ℂ)(R:ℕ→ℕ→ℂ)(entry:MachineState) where
  originalNorm:∀i,‖x i‖≤2
  storedLevel:∀h,h<levels → StoredSpatialLevel x h (start+h*levelStorageWords (n-d)) entry.memory
  knownLevel:∀h,h<levels → start+h*levelStorageWords (n-d)+levelStorageWords (n-d)≤entry.indices 31
  directory:ℕ
  sameDirectory:entry.indices (gramDirectoryPort side)=directory
  record:∀h,h<levels → ∀j:Fin (n-d),FirstCellRank x h j →
    PublishedWindow p floor (descriptorAddress directory (n-d) h j.val) (entry.indices 31) x h j R entry.memory
  vector:ℕ→Fin (n-d)→ℕ→ℕ→ℂ
  featureLive:∀h (hh:h<levels) j (first:FirstCellRank x h j),fSlot feat (n-d) q h j.val+
    2*((record h hh j first).cols.length*q)≤entry.indices 31
  featureRead:∀h (hh:h<levels) j (first:FirstCellRank x h j) beta,beta<q → ∀i,i<(record h hh j first).cols.length →
    NLAPolynomialDegree.readComplex entry.memory (fSlot feat (n-d) q h j.val) (i*q+beta)=vector h j beta i
  featureNorm:∀h (hh:h<levels) j (first:FirstCellRank x h j) beta,beta<q → ∀i,i<(record h hh j first).cols.length → ‖vector h j beta i‖≤2

def productRankStart (base k q h j:ℕ):ℕ:=productSlotAddress base k q h j 0

theorem product_rank_next (base k q h j:ℕ):productSlotAddress base k q h j q=productRankStart base k q h (j+1):=by
  simp only [productRankStart,productSlotAddress,productSlotIndex];ring
theorem product_level_next (base k q h:ℕ):productRankStart base k q h k=productRankStart base k q (h+1) 0:=by
  simp only [productRankStart,productSlotAddress,productSlotIndex];ring

structure ProductSweepPrefix {n d p floor start levels feat q:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a:MachineState}
    (book:StaticFeatureCache p floor start levels feat q side x R a)(base h j:ℕ)(s:MachineState):Prop where
  lev:s.indices 190345=h
  rank:s.indices 190521=j
  size:s.indices 190522=n-d
  total:s.indices 190524=levels
  levelPower:s.registers 190368=(2:ℝ)^h
  keep:∀i∈productControlPorts,i∉[190345,190521,191110,191111,191112] → s.indices i=a.indices i
  keepR:∀i∈productControlReals,i≠190368 → s.registers i=a.registers i
  grown:a.indices 31≤s.indices 31
  next:s.indices 31≤productRankStart base (n-d) q h j
  old:∀z,z<a.indices 31 → s.memory z=a.memory z
  done:∀g (gh:g<levels) (r:Fin (n-d)) (first:FirstCellRank x g r),g<h ∨ g=h ∧ r.val<j →
    ComputedColumns p floor (descriptorAddress book.directory (n-d) g r.val) base q g q r (book.record g gh r first) (book.vector g r) s
end NLARootBatch.MomentConstruction
end
