module

public import SpectralRegularisation.Implementation.RootBatchQRSignQueryIndicesWork
public import SpectralRegularisation.Implementation.RootBatchQRSignAllGroupCacheClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
theorem query_all_groups_price {n L : ℕ} (lev : Fin n→ℕ) (n1 : 1≤n) (l1 : 1≤L) (dim : n≤2^L)
    (mass : (∑ i,2^(lev i))≤322*n*L) : signQueryPrefix lev (groupCount lev)+1≤124000*n*L:=by
  classical
  obtain ⟨logM,logn⟩:=sign_query_logs l1 dim
  have per (i : Fin n) : lev i≤9+2*L:=by
    have term : 2^(lev i)≤∑ j,2^(lev j):=Finset.single_le_sum (f:=fun j:Fin n=>(2:ℕ)^(lev j)) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    have maxp : 322*n*L+1≤2^(Nat.clog 2 (322*n*L+1)):=Nat.le_pow_clog (by decide) _
    by_contra! tooBig
    have back : (2:ℕ)^(Nat.clog 2 (322*n*L+1))≤2^(lev i):=Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have gL:=count_le_level_range lev (9+2*L) per
  have gn:=count_le_dimension lev
  have sum:=total_bit_precision lev
  have sz:=total_size lev
  let b:=fun g : Fin (groupCount lev)=>2^(groupLevel lev g)
  let w:=groupSize lev
  have q (g : Fin (groupCount lev)) :
      signRunUsePrice lev g+2 ≤ (612*L+163)+(22*n)+(98+11*L)*w g +376*(w g*b g):=by
    have head:=sign_header_charge lev g l1 dim mass
    have h1:=group_size_positive lev g
    have br : b g≤w g*b g:=by simpa [w] using Nat.mul_le_mul_right (b g) h1
    have lc:=Nat.mul_le_mul_left (w g) logn
    unfold signRunUsePrice signUsePrice;change _≤_+_+_*groupSize lev g+376*(groupSize lev g*2^(groupLevel lev g))
    dsimp [w,b] at br lc;nlinarith
  have total : signQueryPrefix lev (groupCount lev)=∑ g:Fin (groupCount lev),(signRunUsePrice lev g+2):=by
    simp [signQueryPrefix,Finset.sum_range]
  have bound:=Finset.sum_le_sum (s:=Finset.univ) (fun g _=>q g)
  rw [←total] at bound
  have expanded : (∑ g : Fin (groupCount lev),((612*L+163)+(22*n)+(98+11*L)*w g+376*(w g*b g)))=
      (groupCount lev)*(612*L+163)+(groupCount lev)*(22*n)+(98+11*L)*n+376*(∑ i,2^(lev i)):=by
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
      w,b,sz,sum] <;> ring
  rw [expanded] at bound
  have g1:=Nat.mul_le_mul_right (612*L+163) gn
  have g2:=Nat.mul_le_mul_right (22*n) gL
  have m:=Nat.mul_le_mul_left 376 mass
  have nl : n≤n*L:=by simpa using Nat.mul_le_mul_left n l1
  nlinarith
end NLARootBatch.Packed
end
