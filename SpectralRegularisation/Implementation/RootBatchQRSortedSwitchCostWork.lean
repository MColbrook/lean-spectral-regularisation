module

public import SpectralRegularisation.Implementation.RootBatchQRGuardedRebuildCostWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open scoped BigOperators

def qrGroupStart {N : ℕ} (level : Fin N→ℕ) (i : Fin N):Prop:=∀ j,j < i → level j≠level i

theorem qr_group_start_of_transition {N : ℕ} (level : Fin N→ℕ) (dec : Antitone level) (i : Fin N)
    (diff : i.val=0 ∨ ∃ p : Fin N,p.val+1=i.val ∧ level p≠level i) : qrGroupStart level i:=by
  intro k prior eq
  rcases diff with zero|⟨p,adj,ne⟩
  · have : k.val < i.val:=prior;omega
  · have kp : k≤p:=by change k.val≤p.val;change k.val < i.val at prior;omega
    have pi : p ≤ i:=by change p.val ≤ i.val;omega
    have low:=dec pi
    have up:=dec kp
    exact ne (by omega)

theorem qr_group_start_injective {N : ℕ} (level : Fin N→ℕ) (i j : Fin N)
    (si : qrGroupStart level i) (sj : qrGroupStart level j) (heq : level i=level j) : i=j:=by
  rcases lt_trichotomy i j with ij|eq|ji
  · exact (sj i ij heq).elim
  · exact eq
  · exact (si j ji heq.symm).elim

theorem qr_start_le_height {N : ℕ} (level : Fin N→ℕ) (dec : Antitone level) (i : Fin N) :
    i.val≤qrLevelHeight level (level i):=by
  classical
  let S:=Finset.univ.filter (fun j : Fin N=>level i≤level j)
  let g : Fin i.val→S:=fun k=>⟨⟨k.val,k.isLt.trans i.isLt⟩,by
    apply Finset.mem_filter.mpr;exact ⟨Finset.mem_univ _,dec (show (⟨k.val,k.isLt.trans i.isLt⟩:Fin N) ≤ i from k.isLt.le)⟩⟩
  have inject : Function.Injective g:=by intro x y eq;exact Fin.ext (congrArg (fun z:S => z.val.val) eq)
  change i.val≤S.card
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective g inject

theorem qr_sorted_switch_sum {N L : ℕ} (positive : 1≤N) (level : Fin N→ℕ) (dec : Antitone level)
    (switches : Finset (Fin N)) (starts : ∀ i∈switches,qrGroupStart level i)
    (mass : (∑ i,2^(level i))≤322*N*L) :
    (∑ i∈switches,(i.val*(qrReplayCost N (2^(level i))+2)+(40*N+12*2^(level i)+108)))≤4186000*N^2*L:=by
  classical
  let P:=switches.image level
  have occ (h : ℕ) (hh : h∈P) : ∃ i,level i=h:=by obtain ⟨i,_,eq⟩:=Finset.mem_image.mp hh;exact ⟨i,eq⟩
  let F:=fun h=>qrLevelHeight level h*(qrReplayCost N (2^h)+2)+(40*N+12*2^h+108)
  have bij : (∑ h∈P,F h)=∑ i∈switches,F (level i):=by
    apply Finset.sum_image;intro i hi j hj eq;exact qr_group_start_injective level i j (starts i hi) (starts j hj) eq
  calc _ ≤ ∑ i∈switches,F (level i):=by
             apply Finset.sum_le_sum;intro i _;exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (qr_start_le_height level dec i)) _
       _ = ∑ h∈P,F h:=bij.symm
       _ ≤ _:=qr_guarded_rebuild_from_mass positive level P occ (qrLevelHeight level) (fun _ _=>le_rfl) mass
end NLARootBatch.Packed
end
