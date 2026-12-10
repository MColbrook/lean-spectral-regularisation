module

public import SpectralRegularisation.Implementation.RootBatchQRMeasuredMaintenanceCostWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed
open scoped BigOperators

def PreviousBank {n k:ℕ} (level:Fin n→ℕ) (Q:Matrix (Fin n) (Fin k) ℂ) (s:MachineState):Prop:=
  ∀ i:Fin n,i.val+1=k → MatchedQRBank s (2^(level i)) Q

theorem prior_when_positive {n k:ℕ} {level:Fin n→ℕ} {Q:Matrix (Fin n) (Fin k) ℂ} {s:MachineState}
    (under:k ≤ n) (prior:PreviousBank level Q s) (positive:0<k):∃ b,MatchedQRBank s b Q:=by
  let i:Fin n:=⟨k-1,by omega⟩
  exact ⟨_,prior i (by dsimp [i];omega)⟩

theorem genuine_group_start {n:ℕ} (i:Fin n) (level:Fin n→ℕ) (dec:Antitone level)
    {Q:Matrix (Fin n) (Fin i.val) ℂ} {s:MachineState} (rank:s.indices 178101=i.val)
    (bits:s.indices 178103=2^(level i)) (prior:PreviousBank level Q s) (active:qrNeedRebuild s):
    qrGroupStart level i:=by
  apply qr_group_start_of_transition level dec
  by_cases z:i.val=0
  · exact Or.inl z
  · let p:Fin n:=⟨i.val-1,by have hi:=i.isLt;omega⟩
    have adj:p.val+1=i.val:=by dsimp [p];omega
    have mechanism:=(qr_switch_iff_new_bits rank bits (prior p adj)).mp active
    refine Or.inr ⟨p,adj,?_⟩
    intro eq
    rw [eq] at mechanism
    exact z (mechanism.resolve_right (by simp))

open Classical in
def traversalMaintenance {n:ℕ} (level:Fin n→ℕ) (i:Fin n):ℕ:=
  6+qrReplayCost n (2^(level i))+
    if qrGroupStart level i then i.val*(qrReplayCost n (2^(level i))+2)+(40*n+12*2^(level i)+108) else 0

theorem actual_prepare_price {n:ℕ} (i:Fin n) (level:Fin n→ℕ) (dec:Antitone level)
    {Q:Matrix (Fin n) (Fin i.val) ℂ} {s:MachineState} (rank:s.indices 178101=i.val)
    (bits:s.indices 178103=2^(level i)) (prior:PreviousBank level Q s) (u:ℕ)
    (yes:qrNeedRebuild s → u ≤ i.val*(qrReplayCost n (2^(level i))+2)+(40*n+12*2^(level i)+108)+6)
    (no:¬qrNeedRebuild s → u ≤ 6):u+qrReplayCost n (2^(level i)) ≤ traversalMaintenance level i:=by
  classical
  by_cases need:qrNeedRebuild s
  · have release:=genuine_group_start i level dec rank bits prior need
    have time:=yes need
    simp only [traversalMaintenance,if_pos release]
    omega
  · have time:=no need
    unfold traversalMaintenance
    split <;> omega

theorem total_maintenance_price {n L:ℕ} (positive:1 ≤ n) (level:Fin n→ℕ) (dec:Antitone level)
    (mass:(∑ i,2^(level i)) ≤ 322*n*L):
    (∑ i,traversalMaintenance level i) ≤ 6214600*n^2*L+6*n:=by
  classical
  let starts:=Finset.univ.filter (qrGroupStart level)
  apply qr_complete_table_clock positive level dec starts (fun _ h=>(Finset.mem_filter.mp h).2) mass
  intro i
  simp [traversalMaintenance,starts]
end NLARootMixedQR
end
