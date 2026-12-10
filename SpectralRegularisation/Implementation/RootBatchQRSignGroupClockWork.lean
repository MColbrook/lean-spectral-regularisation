module

public import SpectralRegularisation.Implementation.RootBatchQRGuardedRebuildCostWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open scoped BigOperators

theorem sign_table_group_clock {N L : ℕ} (lev : Fin N→ℕ) (P : Finset ℕ) (w : ℕ→ℕ)
    (realized : ∀ h∈P,∃ i:Fin N,lev i=h) (rows : (∑ h∈P,w h)=N)
    (mass : (∑ h∈P,w h*2^h)≤322*N*L) (bits : (∑ i,2^(lev i))≤322*N*L) :
    (∑ h∈P,(2*(11*N+w h*(7*(26*(2^h))+27)+29)+1))≤
      (22*N+59)*(Nat.clog 2 (322*N*L+1)+1)+117208*N*L+54*N:=by
  classical
  have covered : P⊆Finset.range (Nat.clog 2 (322*N*L+1)+1):=by
    intro h hh;obtain ⟨i,eq⟩:=realized h hh
    have term : 2^(lev i)≤∑ k,2^(lev k):=Finset.single_le_sum (f:=fun k : Fin N=>(2:ℕ)^(lev k)) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    rw [eq] at term
    have upper : 322*N*L+1≤2^(Nat.clog 2 (322*N*L+1)):=Nat.le_pow_clog (by decide) _
    have exp : h≤Nat.clog 2 (322*N*L+1):=by
      by_contra! gt
      have p:=Nat.pow_le_pow_right (by decide : 0<2) gt.le
      omega
    exact Finset.mem_range.mpr (by omega)
  have count:=Finset.card_le_card covered
  rw [Finset.card_range] at count
  have rewriteCost (h : ℕ) : 2*(11*N+w h*(7*(26*(2^h))+27)+29)+1=(22*N+59)+(364*(w h*2^h)+54*w h):=by ring
  simp_rw [rewriteCost]
  rw [Finset.sum_add_distrib]
  have e : (∑ h∈P,(364*(w h*2^h)+54*w h))=364*(∑ h∈P,w h*2^h)+54*N:=by rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,rows]
  rw [e,Finset.sum_const]
  simp only [nsmul_eq_mul,Nat.cast_id]
  calc _ ≤ (Nat.clog 2 (322*N*L+1)+1)*(22*N+59)+(364*(322*N*L)+54*N):=Nat.add_le_add (Nat.mul_le_mul_right _ count) (Nat.add_le_add_right (Nat.mul_le_mul_left _ mass) _)
       _ = _:=by ring
end NLARootBatch.Packed
end
