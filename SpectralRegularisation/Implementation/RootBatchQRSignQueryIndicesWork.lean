module

public import SpectralRegularisation.Implementation.RootBatchQRSignQueryRecordedGroupWork
public import SpectralRegularisation.Implementation.RootBatchQRSignAllGroupScheduleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 16000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
def signQueryPrefix {n : ℕ} (lev : Fin n→ℕ) (j : ℕ):ℕ:=∑ i∈Finset.range j,(if h:i<groupCount lev then signRunUsePrice lev ⟨i,h⟩+2 else 0)
theorem query_prefix_step {n : ℕ} (lev : Fin n→ℕ) (j : ℕ) (h : j<groupCount lev):
    signQueryPrefix lev (j+1)=signQueryPrefix lev j+(signRunUsePrice lev ⟨j,h⟩+2):=by
  simp [signQueryPrefix,Finset.sum_range_succ,h]
theorem distinct_query_word {n : ℕ} (level : Fin n→ℕ) (base : ℕ) (g h : Fin (groupCount (orderedLevel level))) (ne : g≠h)
    (i : Fin (groupSize (orderedLevel level) g)) (j : Fin (groupSize (orderedLevel level) h)) (p : Bool):
    signPairAt base (signLabelInGroup level g i)+(if p then 1 else 0)≠signPairAt base (signLabelInGroup level h j) ∧
    signPairAt base (signLabelInGroup level g i)+(if p then 1 else 0)≠signPairAt base (signLabelInGroup level h j)+1:=by
  have different : (signLabelInGroup level g i).val≠(signLabelInGroup level h j).val:=by
    intro eq
    have id : signLabelInGroup level g i=signLabelInGroup level h j:=Fin.ext eq
    have left : level (signLabelInGroup level g i)=groupLevel (orderedLevel level) g:=column_level (orderedLevel level) (ordered_level_antitone level) g i
    have right : level (signLabelInGroup level h j)=groupLevel (orderedLevel level) h:=column_level (orderedLevel level) (ordered_level_antitone level) h j
    apply ne
    apply group_level_injective (orderedLevel level)
    exact left.symm.trans ((congrArg level id).trans right)
  unfold signPairAt;cases p <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
theorem sign_labels_cover {n : ℕ} (level : Fin n→ℕ) (i:Fin n):
    ∃ g : Fin (groupCount (orderedLevel level)),∃ j : Fin (groupSize (orderedLevel level) g),signLabelInGroup level g j=i:=by
  obtain ⟨w,hw⟩:=(sortedPermutation level).surjective i
  obtain ⟨⟨g,j⟩,hj⟩:=(columns_bijective (orderedLevel level) (ordered_level_antitone level)).2 w
  exact ⟨g,j,(congrArg (sortedPermutation level) hj).trans hw⟩
end NLARootBatch.Packed
end
