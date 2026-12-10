module

public import SpectralRegularisation.Implementation.RootBatchDyadicTriangularWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
namespace NLARootBatch.Packed
open scoped BigOperators
def qrReplayCost (N b : ℕ):=49*N+58+4*(N*(7*(26*(8*b))+26)+13*N+30)
def qrLevelHeight {N : ℕ} (level : Fin N→ℕ) (h : ℕ):=(Finset.univ.filter (fun i=>h≤level i)).card
theorem qr_replay_unit_cost {N b : ℕ} (np : 1≤N) (bp : 1≤b) : qrReplayCost N b≤6300*N*b:=by
  have hb : N≤N*b:=by simpa using Nat.mul_le_mul_left N bp
  unfold qrReplayCost;ring_nf;omega
theorem qr_complete_rebuild_cost {N : ℕ} (np : 1≤N) (level : Fin N→ℕ) (P : Finset ℕ)
    (occupied : ∀ h∈P,∃ i,level i=h) (visits : ℕ→ℕ) (limit : ∀ h∈P,visits h≤qrLevelHeight level h) :
    (∑ h∈P,(visits h*qrReplayCost N (2^h)+(40*N+12*(2^h)+100)))≤13000*N*(∑ i,2^(level i)):=by
  classical
  have each (h : ℕ) (hm : h∈P) :
      visits h*qrReplayCost N (2^h)+(40*N+12*(2^h)+100)≤6500*N*(qrLevelHeight level h*2^h):=by
    have bp : 1≤2^h:=Nat.one_le_two_pow
    have hw : 1≤qrLevelHeight level h:=by
      obtain ⟨i,hi⟩:=occupied h hm
      exact Finset.card_pos.mpr ⟨i,by simp [hi]⟩
    have coord:=qr_replay_unit_cost np bp
    have one : N≤N*2^h:=by simpa using Nat.mul_le_mul_left N bp
    have two : 2^h≤N*2^h:=by simpa using Nat.mul_le_mul_right (2^h) np
    have extra : 40*N+12*2^h+100≤200*(N*2^h):=by omega
    have pay:=Nat.mul_le_mul_right (N*2^h) hw
    calc _ ≤ qrLevelHeight level h*(6300*N*2^h)+200*(N*2^h):=Nat.add_le_add (Nat.mul_le_mul (limit h hm) coord) extra
         _ ≤ qrLevelHeight level h*(6300*N*2^h)+200*(qrLevelHeight level h*(N*2^h)):=Nat.add_le_add_left (Nat.mul_le_mul_left _ (by simpa using pay)) _
         _ = _:=by ring
  calc _ ≤ ∑ h∈P,6500*N*(qrLevelHeight level h*2^h):=Finset.sum_le_sum each
       _ = (6500*N)*(∑ h∈P,qrLevelHeight level h*2^h):=by rw [Finset.mul_sum]
       _ ≤ (6500*N)*(2*(∑ i,2^(level i))):=Nat.mul_le_mul_left _ (dyadic_triangular_work P level)
       _ = _:=by ring
end NLARootBatch.Packed
end
