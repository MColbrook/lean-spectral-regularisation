module

public import SpectralRegularisation.Implementation.RootBatchQRSignGroupClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open scoped BigOperators

theorem sign_query_logs {n L : ℕ} (l1 : 1≤L) (dim : n≤2^L) :
    Nat.clog 2 (322*n*L+1)≤9+2*L ∧ Nat.clog 2 (n+1)≤L+1:=by
  have lp : L≤2^L:=Nat.le_of_lt (Nat.lt_two_pow_self)
  have m:=Nat.mul_le_mul dim lp
  have mpos : 0<2^L*2^L:=by positivity
  have expanded : (2:ℕ)^(9+2*L)=512*(2^L*2^L):=by rw [show 9+2*L=9+(L+L) by omega,pow_add,pow_add];norm_num
  have mass : 322*n*L+1≤2^(9+2*L):=by rw [expanded];nlinarith
  have small : n+1≤2^(L+1):=by
    rw [pow_succ]
    have pos : 0<(2:ℕ)^L:=by positivity
    omega
  constructor
  · exact (Nat.clog_mono_right 2 mass).trans_eq (Nat.clog_pow 2 _ (by decide))
  · exact (Nat.clog_mono_right 2 small).trans_eq (Nat.clog_pow 2 _ (by decide))

theorem sign_scattered_group_clock {n L : ℕ} (lev : Fin n→ℕ) (P : Finset ℕ) (w : ℕ→ℕ) (n1 : 1≤n) (l1 : 1≤L) (dim : n≤2^L)
    (realized : ∀ h∈P,∃ i:Fin n,lev i=h) (rows : (∑ h∈P,w h)=n) (occupied : ∀ h∈P,1≤w h)
    (mass : (∑ h∈P,w h*2^h)≤322*n*L) (bits : (∑ i,2^(lev i))≤322*n*L) :
    (∑ h∈P,(2*(11*n+w h*(7*(26*(2^h))+27)+29)+w h*(30+11*Nat.clog 2 (n+1))+4))≤120000*n*L:=by
  classical
  obtain ⟨hl,hn⟩:=sign_query_logs l1 dim
  have q:=sign_table_group_clock lev P w realized rows mass bits
  have g : P.card≤n:=by calc P.card = ∑ i∈P,1:=by simp
                             _ ≤ ∑ i∈P,w i:=Finset.sum_le_sum occupied
                             _ = n:=rows
  have eq (h : ℕ) : 2*(11*n+w h*(7*(26*(2^h))+27)+29)+w h*(30+11*Nat.clog 2 (n+1))+4=
      (2*(11*n+w h*(7*(26*(2^h))+27)+29)+1)+(w h*(30+11*Nat.clog 2 (n+1))+3):=by omega
  simp_rw [eq]
  rw [Finset.sum_add_distrib]
  have add : (∑ h∈P,(w h*(30+11*Nat.clog 2 (n+1))+3))=n*(30+11*Nat.clog 2 (n+1))+P.card*3:=by
    rw [Finset.sum_add_distrib,←Finset.sum_mul,rows,Finset.sum_const];simp
  rw [add]
  have q2:=Nat.mul_le_mul_left (22*n+59) (Nat.add_le_add_right hl 1)
  have q3:=Nat.mul_le_mul_left n (Nat.add_le_add_left (Nat.mul_le_mul_left 11 hn) 30)
  have nle : n≤n*L:=by simpa using Nat.mul_le_mul_left n l1
  have lle : L≤n*L:=by simpa using Nat.mul_le_mul_right L n1
  nlinarith
end NLARootBatch.Packed
end
