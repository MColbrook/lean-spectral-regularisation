module

public import SpectralRegularisation.Implementation.RootBatchQRSignMatrixEntriesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed

/-- The cache starts at the precomputation frontier. The preceding occupied
groups contain exactly `start` rows, independent of their individual widths. -/
def signGroupArena (base n rank start : ℕ):ℕ:=base+4*n*rank+(4*n+2)*start
def signCachePlaneBase (base n m : ℕ) (part : Bool):ℕ:=base+2*n+2*(m*n)+(if part then m*n+m+n else 0)
def signCacheBias (base n m : ℕ) (part : Bool):ℕ:=signCachePlaneBase base n m part+m*n
def signCacheColumns (base n m : ℕ) (part : Bool):ℕ:=signCacheBias base n m part+m
def signCacheTop (base n m : ℕ):ℕ:=base+2*n+2*(m*n)+2*(m*n+m+n)

theorem sign_cache_arena_step (base n rank start m : ℕ):
    signCacheTop (signGroupArena base n rank start) n m=signGroupArena base n (rank+1) (start+m):=by unfold signGroupArena signCacheTop;ring

theorem sign_cache_location_bounds (base n m : ℕ) (part : Bool):
    base≤signCacheBias base n m part ∧ signCacheBias base n m part+m≤signCacheTop base n m ∧
    base≤signCacheColumns base n m part ∧ signCacheColumns base n m part+n≤signCacheTop base n m:=by
  cases part <;> unfold signCacheBias signCacheColumns signCacheBias signCachePlaneBase signCacheTop <;> simp <;> omega

theorem sign_cache_storage_bound (base n rank start : ℕ) (groups : rank≤n) (rows : start≤n) (n1 : 1≤n) :
    signGroupArena base n rank start≤base+10*n^2:=by
  have big:=Nat.mul_le_mul_left (4*n) groups
  have wide:=Nat.mul_le_mul_left (4*n+2) rows
  have n2 : n≤n*n:=by simpa using Nat.mul_le_mul_left n n1
  unfold signGroupArena;nlinarith
end NLARootBatch.Packed
end
