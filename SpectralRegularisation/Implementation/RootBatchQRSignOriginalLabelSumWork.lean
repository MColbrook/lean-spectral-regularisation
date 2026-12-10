module

public import SpectralRegularisation.Implementation.RootBatchQRSignPrepareRecordedGroupWork
public import SpectralRegularisation.Implementation.RootBatchQRSignQueryPersistentCacheWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

def signLabelInGroup {n : ℕ} (level : Fin n→ℕ) (g : Fin (groupCount (orderedLevel level)))
    (i : Fin (groupSize (orderedLevel level) g)) : Fin n:=
  sortedPermutation level (NLARootBatch.OccupiedGroups.column (orderedLevel level) g i)
theorem original_label_in_group {n : ℕ} (level : Fin n→ℕ) (g : Fin (groupCount (orderedLevel level))) (i : Fin (groupSize (orderedLevel level) g)):
    signOriginalLabel level (runStart (orderedLevel level) g) i.val=(signLabelInGroup level g i).val:=by
  have h : runStart (orderedLevel level) g+i.val<n:=(NLARootBatch.OccupiedGroups.column (orderedLevel level) g i).isLt
  simp only [signOriginalLabel,dif_pos h];rfl

theorem sign_label_pair_injective {n : ℕ} (level : Fin n→ℕ) :
    Function.Injective (fun p : Σ g : Fin (groupCount (orderedLevel level)), Fin (groupSize (orderedLevel level) g)=>signLabelInGroup level p.1 p.2):=by
  intro p q eq
  apply (columns_bijective (orderedLevel level) (ordered_level_antitone level)).1
  exact (sortedPermutation level).injective eq

def signReferenceSum {n : ℕ} (sig : MachineState) (nom : Bool→ℕ) (side part : Bool) (X W : CMatrix n) (level : Fin n→ℕ) (label : Fin n):ℝ:=
  ∑ j:Fin n,signMatrixWord (2^(level label)) side (complexPlane part (if side then X j label else W label j))*sig.memory (nom side+j.val)

theorem cached_sum_in_original_order {n : ℕ} (level : Fin n→ℕ) (g : Fin (groupCount (orderedLevel level)))
    (side : Bool) (X W : CMatrix n) (sig : MachineState) (nom : Bool→ℕ) (z : ℕ→ℕ→ℂ)
    (linked : ∀ i : Fin (groupSize (orderedLevel level) g),∀ j : Fin n,z i.val j.val=(if side then X j (signLabelInGroup level g i) else W (signLabelInGroup level g i) j))
    (i : Fin (groupSize (orderedLevel level) g)) (part : Bool) :
    (∑ j∈Finset.range n,signMatrixWord (2^(groupLevel (orderedLevel level) g)) side (complexPlane part (z i.val j))*sig.memory (nom side+j))
      =signReferenceSum sig nom side part X W level (signLabelInGroup level g i):=by
  have lv : level (signLabelInGroup level g i)=groupLevel (orderedLevel level) g:=column_level (orderedLevel level) (ordered_level_antitone level) g i
  rw [Finset.sum_range,signReferenceSum,lv]
  exact Finset.sum_congr rfl (fun j _=>by rw [linked i j])

theorem cached_entry_bounds {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2) (side : Bool) :
    let level:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel level
    ∀ g : Fin (groupCount lev),∀ z : ℕ→ℕ→ℂ,
    (∀ i : Fin (groupSize lev g),∀ j : Fin p.n,z i.val j.val=(if side then physicalX p.n ref j (signLabelInGroup level g i) else physicalW p.n ref (signLabelInGroup level g i) j)) →
    ∀ i<groupSize lev g,∀ j<p.n,‖z i j‖≤signMatrixScale (2^groupLevel lev g) side:=by
  intro level lev g z link i hi j hj
  let a : Fin (groupSize lev g):=⟨i,hi⟩;let k : Fin p.n:=⟨j,hj⟩
  have h:=observed_group_entry_bound obs flag side ref rfl rfl g a k
  have lab : signOriginalLabel level (runStart lev g) a.val=(signLabelInGroup level g a).val:=original_label_in_group level g a
  change ‖signOriginalEntry ref side p.n (signOriginalLabel level (runStart lev g) a.val) k.val‖≤_ at h
  rw [lab,sign_original_entry_identify] at h
  change ‖z a.val k.val‖≤_;rw [link a k];exact h
end NLARootBatch.Packed
end
