module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialRankTariffsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry
open scoped BigOperators
theorem fill_priced_spatial_levels (side:Bool){n d p floor levels start:ℕ}(x:Fin (n-d)→ℂ)(R:ℕ→ℕ→ℂ)(a:MachineState)
    (physical:SpatialCacheInput p floor start levels side x R a)
    (h:a.indices 190345=0)(j:a.indices 190521=0)(k:a.indices 190522=n-d)(H:a.indices 190524=levels)(one:a.registers 190368=1):
    ∃t f,execute (cacheSpatialLevels side) t {a with pc:=0}=some f ∧ Halted (cacheSpatialLevels side) f ∧
      t≤levels*(spatialLevelTime (n-d) (momentPackingBits n p)+9)+1 ∧
      f.indices 31≤a.indices 31+levels*(3*((n-d)*(n-d))+19686*(n-d)) ∧
      SpatialCachePrefix p floor levels side x R a levels 0 f:=by
  classical
  obtain ⟨t,f,ex,hh,bill,known,top⟩:=fill_spatial_levels side x R a physical h j k H one
  let b:=momentPackingBits n p
  have time:(∑g∈Finset.range levels,((∑v∈Finset.range (n-d),(spatialRankBill b x g v+2))+9))≤levels*(spatialLevelTime (n-d) b+9):=by
    calc
      _≤∑_g∈Finset.range levels,(spatialLevelTime (n-d) b+9):=Finset.sum_le_sum (fun g hg=>Nat.add_le_add_right (rank_time_per_level physical g (Finset.mem_range.mp hg) b) 9)
      _=_:=by simp [nsmul_eq_mul]
  have space:spentAt x levels 0≤levels*(3*((n-d)*(n-d))+19686*(n-d)):=by
    simp only [spentAt,Finset.range_zero,Finset.sum_empty,add_zero]
    calc
      _≤∑_g∈Finset.range levels,(3*((n-d)*(n-d))+19686*(n-d)):=Finset.sum_le_sum (fun g hg=>rank_space_per_level physical g (Finset.mem_range.mp hg))
      _=_:=by simp [nsmul_eq_mul]
  exact ⟨t,f,ex,hh,bill.trans (Nat.add_le_add_right time 1),top.le.trans (Nat.add_le_add_left space _),known⟩
end NLARootBatch.MomentConstruction
end
