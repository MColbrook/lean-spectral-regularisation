module

public import SpectralRegularisation.Implementation.RootBatchReferenceCompleteCoarseAtlasWork
public import SpectralRegularisation.Implementation.RootBatchReferenceLevelRangeExistenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 21000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed
structure AtlasInput {n d p floor top start T r s B E:ℕ}{side:Bool}{x:Fin (n-d) → ℂ}{U:Fin (n-d) → Fin r → ℂ}{R:ℕ → ℕ → ℂ}{seed:MachineState}
    (bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed)
    (features old initial:MachineState):Prop where
  featuresDone:FeaturePrefix bk (T+1) 0 features
  featureEnd:E=B+featureSlabSize T (n-d) (r*s)
  productsEnd:old.indices 31=productSlabEnd E (n-d) (r*s) (T+1)
  sameFeatures:∀z,z<E → old.memory z=features.memory z
  products:∀h (hl:h<T+1)(i:Fin (n-d))(first:FirstCellRank x h i),
    ComputedColumns p floor (descriptorAddress (seed.indices (gramDirectoryPort side)) (n-d) h i.val) E (r*s) h (r*s) i
      (bk.record h hl i first) (fun b j=>NLAPolynomialDegree.readComplex features.memory (featureSlabSlot B (n-d) (r*s) h i.val) (j*(r*s)+b)) old
  npos:1≤n
  unit:∀c,(∑z,Complex.normSq (U z c))≤1
  radius:∀j,‖x j‖≤2
  space:TicketSpatialSource x T start top initial
  topOld:top≤old.indices 31
  sourceWords:∀z,z<top → initial.memory z=seed.memory z
  directory:initial.indices (gramDirectoryPort side)=seed.indices (gramDirectoryPort side)
  dimension:initial.indices 192407=n-d
  featureWidth:initial.indices 192408=r*s
  featureBase:initial.indices 192300=B
  prodBase:initial.indices 192200=E
  prodStride:initial.indices 192201=productSlotSize (n-d) (r*s)
  scheduleStride:initial.indices 191522=(T+1)*(n-d)
  oldLive:old.indices 31≤ initial.indices 192100
  frozen:∀z,z<old.indices 31 → initial.memory z=old.memory z
  arena:initial.indices 192100+2*initial.indices 192101^2≤ initial.indices 31
  positive:0< initial.indices 192101
  capacity:(T+1)*(n-d)*(r*s)≤ initial.indices 192101
  scheduleRoom:pairScheduleEnd (initial.indices 191520) T (n-d)≤ initial.indices 192100
  tickets:∀h (hl:h<T+1)(i:Fin (n-d))(first:FirstCellRank x h i) v,v<T+1-h → 
     ∀o:Fin (bk.record h hl i first).rows.length,PairTicket x (h+v) (bk.record h hl i first).rows[o.val]
       (pairScheduleBase (initial.indices 191520) T (n-d) h i.val+2*(v*(bk.record h hl i first).rows.length+o.val)) initial.memory
theorem atlas_schedule_limit {k T h j b m:ℕ}(lev:h<T+1)(rank:j<k)(count:m≤k):
    pairScheduleBase b T k h j+2*((T+1-h)*m)≤pairScheduleEnd b T k:=by
  change _≤pairScheduleBase b T k (T+1) 0
  apply pair_schedule_region_before b count
  have inc:=Nat.mul_le_mul_right k lev
  change (h+1)*k≤(T+1)*k at inc
  rw [Nat.add_mul,Nat.one_mul] at inc;omega
theorem atlas_coarse_fits {k T h j q D:ℕ}(lev:h<T+1)(rank:j<k)(size:(T+1)*k*q≤D):
    (h*k+j)*q+q≤D:=by
  have inc:=Nat.mul_le_mul_right k lev
  change (h+1)*k≤(T+1)*k at inc
  rw [Nat.add_mul,Nat.one_mul] at inc
  have eq:=Nat.mul_le_mul_right q (show h*k+j+1≤(T+1)*k by omega)
  rw [Nat.add_mul,Nat.one_mul] at eq;exact eq.trans size
end NLARootBatch.MomentGeometry
end
