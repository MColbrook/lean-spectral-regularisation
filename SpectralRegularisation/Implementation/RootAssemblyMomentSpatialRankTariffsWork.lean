module

public import SpectralRegularisation.Implementation.RootAssemblyMomentFillSpatialLevelsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentOccupiedWindowClockWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialCellSlicesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.MomentConstruction
open NLARootBatch.MomentGeometry
open scoped BigOperators
def spatialLevelTime (k b:ℕ):ℕ:=44*k+indexedLevelPrice k+k*k*(85+22*Nat.clog 2 k)+k*(118362+9*b)
theorem rank_time_per_level {n d p floor levels start:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a:DeterministicSpectralRegularisation.MachineState}
    (physical:SpatialCacheInput p floor start levels side x R a)(h:ℕ)(hl:h<levels)(b:ℕ):
    (∑ j∈Finset.range (n-d),(spatialRankBill b x h j+2))≤spatialLevelTime (n-d) b:=by
  classical
  let key:=spatialKeys x h
  let owners:Finset (Fin (n-d)):=Finset.univ.filter (FirstCellRank x h)
  let fee:=fun I=>buildWindowCost (n-d) b (neighborhoodSources 40 key I).card (Finset.univ.filter (fun i=>key i=I)).card
  have pay(j:Fin (n-d)):spatialRankBill b x h j.val+2≤44+(if FirstCellRank x h j then fee (sortedRankCell x h j) else 0):=by
    simp only [spatialRankBill,dif_pos j.isLt]
    by_cases good:FirstCellRank x h j
    · simp [conditionalClock,good,fee,key,canonicalRows,canonicalCols];omega
    · simp [conditionalClock,good]
  have inject: (∑j∈owners,fee (sortedRankCell x h j))≤∑I∈occupied key,fee I:=
    sum_first_rows x owners fee (fun u hi=>(Finset.mem_filter.mp hi).2) (fun u _=>physical.cell_slice_exists h hl u)
  have sumFees:=total_occupied_window_cost key b
  rw [Finset.sum_range]
  calc
    _≤∑ j:Fin (n-d),(44+(if FirstCellRank x h j then fee (sortedRankCell x h j) else 0)):=Finset.sum_le_sum (fun i _=>pay i)
    _=44*(n-d)+∑j∈owners,fee (sortedRankCell x h j):=by
      simp [owners,Finset.sum_add_distrib,Finset.sum_filter,Nat.mul_comm]
    _≤44*(n-d)+(indexedLevelPrice (n-d)+(n-d)*(n-d)*(85+22*Nat.clog 2 (n-d))+(n-d)*(118362+9*b)):=Nat.add_le_add_left (inject.trans sumFees) _
    _=spatialLevelTime (n-d) b:=by unfold spatialLevelTime;omega

theorem rank_space_per_level {n d p floor levels start:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a:DeterministicSpectralRegularisation.MachineState}
    (physical:SpatialCacheInput p floor start levels side x R a)(h:ℕ)(hl:h<levels):
    (∑j∈Finset.range (n-d),labelSpace x h j)≤3*((n-d)*(n-d))+19686*(n-d):=by
  classical
  let key:=spatialKeys x h
  let owners:Finset (Fin (n-d)):=Finset.univ.filter (FirstCellRank x h)
  let fee:=fun I=>spatialCellSpace (n-d) (neighborhoodSources 40 key I).card (Finset.univ.filter (fun i=>key i=I)).card
  have frame:(∑j∈owners,fee (sortedRankCell x h j))≤∑I∈occupied key,fee I:=
    sum_first_rows x owners fee (fun j mem=>(Finset.mem_filter.mp mem).2) (fun j _=>physical.cell_slice_exists h hl j)
  rw [Finset.sum_range]
  calc
    _=∑j∈owners,fee (sortedRankCell x h j):=by
      simp [owners,Finset.sum_filter,labelSpace,conditionalSpace,fee,canonicalRows,canonicalCols,key]
    _≤_:=frame.trans (spatial_cell_space_per_level key)
end NLARootBatch.MomentConstruction
end
