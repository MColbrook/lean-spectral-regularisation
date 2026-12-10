module

public import SpectralRegularisation.Implementation.RootBatchQRSortedSwitchCostWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open scoped BigOperators

/-- The complete resident-table maintenance price includes the precision test on every
column, every newly computed column append, and prior-column replay when the test fires. -/
theorem qr_complete_table_clock {N L : ℕ} (positive : 1≤N) (level : Fin N→ℕ) (dec : Antitone level)
    (switches : Finset (Fin N)) (starts : ∀ i∈switches,qrGroupStart level i)
    (mass : (∑ i,2^(level i))≤322*N*L) (ticks : Fin N→ℕ)
    (per : ∀ i,ticks i≤6+qrReplayCost N (2^(level i))+
      if i∈switches then i.val*(qrReplayCost N (2^(level i))+2)+(40*N+12*2^(level i)+108) else 0) :
    (∑ i,ticks i)≤6214600*N^2*L+6*N:=by
  classical
  let rebuild:Fin N→ℕ:=fun i=>i.val*(qrReplayCost N (2^(level i))+2)+(40*N+12*2^(level i)+108)
  have rerun:=qr_sorted_switch_sum positive level dec switches starts mass
  have switchSum : (∑ i,if i∈switches then rebuild i else 0)=(∑ i∈switches,rebuild i):=by
    rw [←Finset.sum_filter];simp
  have perCol:(∑ i,qrReplayCost N (2^(level i)))≤2028600*N^2*L:=by
    calc _ ≤ ∑ i,(6300*N)*2^(level i):=Finset.sum_le_sum (fun i _=>qr_replay_unit_cost positive Nat.one_le_two_pow)
         _ = (6300*N)*(∑ i,2^(level i)):=by rw [Finset.mul_sum]
         _ ≤ (6300*N)*(322*N*L):=Nat.mul_le_mul_left _ mass
         _ = _:=by ring
  calc _ ≤ ∑ i,((6+qrReplayCost N (2^(level i)))+(if i∈switches then rebuild i else 0)):=Finset.sum_le_sum fun i _=>per i
       _ ≤ _:=by
          rw [Finset.sum_add_distrib,Finset.sum_add_distrib,switchSum]
          have constant : (∑ _i : Fin N,(6 : ℕ))=6*N:=by simp [Nat.mul_comm]
          rw [constant]
          change (∑ i∈switches,rebuild i)≤_ at rerun
          calc _ ≤ (6*N+2028600*N^2*L)+4186000*N^2*L:=Nat.add_le_add (Nat.add_le_add_left perCol _) rerun
               _ = _:=by ring
end NLARootBatch.Packed
end
