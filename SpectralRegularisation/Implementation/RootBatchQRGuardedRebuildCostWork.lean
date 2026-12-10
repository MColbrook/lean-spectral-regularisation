module

public import SpectralRegularisation.Implementation.RootBatchQRGeometricRebuildCostWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
namespace NLARootBatch.Packed
open scoped BigOperators
theorem qr_guarded_replay_cost {N b : ℕ} (np : 1≤N) (bp : 1≤b) : qrReplayCost N b+2≤6300*N*b:=by
  have hb : N≤N*b:=by simpa using Nat.mul_le_mul_left N bp
  unfold qrReplayCost;ring_nf;omega
theorem qr_guarded_group_rebuild_cost {N : ℕ} (np : 1≤N) (level : Fin N→ℕ) (P : Finset ℕ)
    (occupied : ∀ h∈P,∃ i,level i=h) (visits : ℕ→ℕ) (limit : ∀ h∈P,visits h≤qrLevelHeight level h) :
    (∑ h∈P,(visits h*(qrReplayCost N (2^h)+2)+(40*N+12*(2^h)+108)))≤13000*N*(∑ i,2^(level i)):=by
  classical
  have each (h : ℕ) (hm : h∈P) :
      visits h*(qrReplayCost N (2^h)+2)+(40*N+12*(2^h)+108)≤6500*N*(qrLevelHeight level h*2^h):=by
    have bp : 1≤2^h:=Nat.one_le_two_pow
    have hw : 1≤qrLevelHeight level h:=by
      obtain ⟨i,hi⟩:=occupied h hm
      exact Finset.card_pos.mpr ⟨i,by simp [hi]⟩
    have coord:=qr_guarded_replay_cost np bp
    have one : N≤N*2^h:=by simpa using Nat.mul_le_mul_left N bp
    have two : 2^h≤N*2^h:=by simpa using Nat.mul_le_mul_right (2^h) np
    have extra : 40*N+12*2^h+108≤200*(N*2^h):=by omega
    have pay:=Nat.mul_le_mul_right (N*2^h) hw
    calc _ ≤ qrLevelHeight level h*(6300*N*2^h)+200*(N*2^h):=Nat.add_le_add (Nat.mul_le_mul (limit h hm) coord) extra
         _ ≤ qrLevelHeight level h*(6300*N*2^h)+200*(qrLevelHeight level h*(N*2^h)):=Nat.add_le_add_left (Nat.mul_le_mul_left _ (by simpa using pay)) _
         _ = _:=by ring
  calc _ ≤ ∑ h∈P,6500*N*(qrLevelHeight level h*2^h):=Finset.sum_le_sum each
       _ = (6500*N)*(∑ h∈P,qrLevelHeight level h*2^h):=by rw [Finset.mul_sum]
       _ ≤ (6500*N)*(2*(∑ i,2^(level i))):=Nat.mul_le_mul_left _ (dyadic_triangular_work P level)
       _ = _:=by ring
theorem qr_guarded_rebuild_from_mass {N L : ℕ} (np : 1≤N) (level : Fin N→ℕ) (P : Finset ℕ)
    (occupied : ∀ h∈P,∃ i,level i=h) (visits : ℕ→ℕ) (limit : ∀ h∈P,visits h≤qrLevelHeight level h)
    (mass : (∑ i,2^(level i))≤322*N*L) :
    (∑ h∈P,(visits h*(qrReplayCost N (2^h)+2)+(40*N+12*(2^h)+108)))≤4186000*N^2*L:=by
  calc _ ≤13000*N*(∑ i,2^(level i)):=qr_guarded_group_rebuild_cost np level P occupied visits limit
       _ ≤13000*N*(322*N*L):=Nat.mul_le_mul_left _ mass
       _ = _:=by ring
end NLARootBatch.Packed
end
