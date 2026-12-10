module

public import SpectralRegularisation.Implementation.RootBatchQRSignAllGroupScheduleWork
public import SpectralRegularisation.Implementation.RootBatchQRSignBuildCacheTotalWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
open scoped BigOperators

theorem sign_header_charge {n L : ℕ} (lev : Fin n→ℕ) (g : Fin (groupCount lev)) (l1 : 1≤L)
    (dim : n≤2^L) (mass : (∑ i,2^(lev i))≤322*n*L) : signLoadPrice lev g≤612*L:=by
  obtain ⟨hlog,nlog⟩:=sign_query_logs l1 dim
  have ss:=height_run_start_size lev g;have lim:=height_le_dimension lev g
  have exp : groupLevel lev g≤2^(groupLevel lev g):=Nat.lt_two_pow_self.le
  obtain ⟨j,hj⟩:=group_surjective lev g
  have eq : lev j=groupLevel lev g:=by rw [←hj];exact (level_of_group lev j).symm
  have elem:=(Finset.single_le_sum (f:=fun i:Fin n=>(2:ℕ)^(lev i)) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)).trans mass
  rw [eq] at elem
  have lo (k : ℕ) (h : k≤n) : Nat.clog 2 (k+1)≤L+1:=(Nat.clog_mono_right _ (by omega)).trans nlog
  have hi (k : ℕ) (h : k≤322*n*L) : Nat.clog 2 (k+1)≤9+2*L:=(Nat.clog_mono_right _ (by omega)).trans hlog
  have s0:=lo (runStart lev g) (by omega);have s1:=lo (groupSize lev g) (by omega);have s2:=lo _ lim
  have b:=hi _ elem;have e:=hi _ (exp.trans elem);unfold signLoadPrice;omega

theorem observed_cache_build_clock {n L : ℕ} (lev : Fin n→ℕ) (n1 : 1≤n) (l1 : 1≤L)
    (dim : n≤2^L) (mass : (∑ i,2^(lev i))≤322*n*L) : cachePricePrefix lev (groupCount lev)+1≤259000*n^2*L:=by
  have bound:=sign_build_cache_total n L (groupSize lev) (fun g=>2^groupLevel lev g) n1 (group_size_positive lev)
    (fun g=>Nat.one_le_two_pow) ((total_bit_precision lev).le.trans mass)
  have gc:=count_le_dimension lev
  have pref : cachePricePrefix lev (groupCount lev)=∑ g:Fin (groupCount lev),cacheRunTariff lev g:=by
    simp [cachePricePrefix,Finset.sum_range]
  rw [pref]
  have expand : (∑ g:Fin (groupCount lev),cacheRunTariff lev g)=
      (∑ g:Fin (groupCount lev),(signLoadPrice lev g+3))+
      ∑ g:Fin (groupCount lev),signBuildCachePrice n (groupSize lev g) (2^groupLevel lev g):=by
    rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _;unfold cacheRunTariff;omega
  have small : (∑ g:Fin (groupCount lev),(signLoadPrice lev g+3))≤(groupCount lev)*(612*L+3):=by
    calc _ ≤ ∑ _g:Fin (groupCount lev),(612*L+3):=Finset.sum_le_sum (fun g _=>Nat.add_le_add_right (sign_header_charge lev g l1 dim mass) 3)
         _ = _:=by simp
  rw [expand]
  have gc2:=Nat.mul_le_mul_right (612*L+3) gc
  have nl : n≤n*L:=by simpa using Nat.mul_le_mul_left n l1
  have sq : n≤n*n:=by simpa using Nat.mul_le_mul_left n n1
  have q:=Nat.mul_le_mul_right L sq
  nlinarith
end NLARootBatch.Packed
end
