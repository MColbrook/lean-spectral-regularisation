module

public import SpectralRegularisation.Implementation.RootBatchQRSignPrepareRecordedGroupWork
public import SpectralRegularisation.Implementation.RootBatchPrecisionDirectoryFromSortWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootBatch.ReferenceTransport

theorem cache_arena_after_run {n : ℕ} (lev : Fin n→ℕ) (base j : ℕ) (hi : j<groupCount lev):
    signCacheTop (signGroupArena base n j (directoryCursor lev j)) n (groupSize lev ⟨j,hi⟩)
      =signGroupArena base n (j+1) (directoryCursor lev (j+1)):=by
  rw [←cursor_after_run lev j hi,height_run_start_size,show directoryCursor lev j=runStart lev ⟨j,hi⟩ by simp [directoryCursor,hi]]
  exact sign_cache_arena_step _ _ _ _ _

theorem sign_stored_run_frame {n : ℕ} (lev : Fin n→ℕ) (p cap : ℕ) (g : Fin (groupCount lev)) {mem old : ℕ→ℝ}
    (room : p+5*groupCount lev≤cap) (fr : ∀ x,x<cap → mem x=old x) (record : StoredRun lev p g old):
    StoredRun lev p g mem:=by
  obtain ⟨a,b,c,d,e⟩:=record;have h:=g.isLt
  exact ⟨(fr _ (by omega)).trans a,(fr _ (by omega)).trans b,(fr _ (by omega)).trans c,(fr _ (by omega)).trans d,(fr _ (by omega)).trans e⟩

def cacheRunTariff {n : ℕ} (lev : Fin n→ℕ) (g : Fin (groupCount lev)):=signLoadPrice lev g+1+signBuildCachePrice n (groupSize lev g) (2^groupLevel lev g)+2
def cachePricePrefix {n : ℕ} (lev : Fin n→ℕ) (j : ℕ):ℕ:=∑ i∈Finset.range j,(if h:i<groupCount lev then cacheRunTariff lev ⟨i,h⟩ else 0)
theorem cache_price_step {n : ℕ} (lev : Fin n→ℕ) (j : ℕ) (h : j<groupCount lev):
    cachePricePrefix lev (j+1)=cachePricePrefix lev j+cacheRunTariff lev ⟨j,h⟩:=by simp [cachePricePrefix,Finset.sum_range_succ,h]
end NLARootBatch.Packed
end
