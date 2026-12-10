module

public import SpectralRegularisation.Implementation.RootBatchQRCompleteTableClockWork
public import SpectralRegularisation.Implementation.RootBatchQRPhysicalSwitchCriterionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation
open scoped BigOperators
open Classical in
def qrExecutedSwitches {N : ℕ} (states : Fin N→MachineState):Finset (Fin N):=
  Finset.univ.filter (fun i=>qrNeedRebuild (states i))

theorem qr_executed_switch_is_start {N : ℕ} (states : Fin N→MachineState) (level : Fin N→ℕ) (desc : Antitone level)
    (rank : ∀ i,(states i).indices 178101=i.val) (bits : ∀ i,(states i).indices 178103=2^(level i))
    (previous : ∀ i p : Fin N,p.val+1=i.val → ∃ Q : Matrix (Fin N) (Fin i.val) ℂ,MatchedQRBank (states i) (2^(level p)) Q) :
    ∀ i∈qrExecutedSwitches states,qrGroupStart level i:=by
  classical
  intro i active;have needed : qrNeedRebuild (states i):=(Finset.mem_filter.mp active).2
  apply qr_group_start_of_transition level desc
  by_cases zero : i.val=0
  · exact Or.inl zero
  · let p : Fin N:=⟨i.val-1,by have :=i.isLt;omega⟩
    have adj : p.val+1=i.val:=by dsimp [p];omega
    obtain ⟨Q,bank⟩:=previous i p adj
    have reason:=(qr_switch_iff_new_bits (rank i) (bits i) bank).mp needed
    refine Or.inr ⟨p,adj,?_⟩
    intro h;rw [h] at reason;simp only [ne_self_iff_false,or_false] at reason
    exact zero reason

theorem qr_executed_table_clock {N L : ℕ} (positive : 1≤N) (states : Fin N→MachineState) (level : Fin N→ℕ) (desc : Antitone level)
    (rank : ∀ i,(states i).indices 178101=i.val) (bits : ∀ i,(states i).indices 178103=2^(level i))
    (previous : ∀ i p : Fin N,p.val+1=i.val → ∃ Q : Matrix (Fin N) (Fin i.val) ℂ,MatchedQRBank (states i) (2^(level p)) Q)
    (mass : (∑ i,2^(level i))≤322*N*L) (prep push : Fin N→ℕ)
    (yes : ∀ i,qrNeedRebuild (states i) → prep i ≤ i.val*(qrReplayCost N (2^(level i))+2)+(40*N+12*2^(level i)+108)+6)
    (no : ∀ i,¬qrNeedRebuild (states i) → prep i≤6) (put : ∀ i,push i≤qrReplayCost N (2^(level i))) :
    (∑ i,(prep i+push i))≤6214600*N^2*L+6*N:=by
  classical
  apply qr_complete_table_clock positive level desc (qrExecutedSwitches states)
    (qr_executed_switch_is_start states level desc rank bits previous) mass
  intro i;have lt:=put i
  by_cases h : qrNeedRebuild (states i)
  · have inc : i∈qrExecutedSwitches states:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    simp only [if_pos inc];have go:=yes i h;omega
  · have inc : i∉qrExecutedSwitches states:=fun hm=>h (Finset.mem_filter.mp hm).2
    simp only [if_neg inc];have stay:=no i h;omega
end NLARootBatch.Packed
end
