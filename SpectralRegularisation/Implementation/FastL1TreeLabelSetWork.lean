module

public import SpectralRegularisation.Implementation.FastL1TreeLevelMathWork

@[expose] public section

/-! Original-label sets of logical node intervals. The rank-to-label map
is a proof model derived from the generated/sorted records; no such map
is a runtime or raw endpoint input. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeLabelSet
open NLAFastL1TreeShape NLAFastL1TreeLevelMath

def nodeLabels (n row height : ℕ) (labels : ℕ → ℕ) : Finset ℕ:=
  (leaves n row height).image labels

theorem label_mem_iff (n row h g : ℕ) (labels : ℕ → ℕ) (hg : g<n)
    (hInj : ∀ i<n,∀ j<n,labels i=labels j → i=j) :
    labels g∈nodeLabels n row h labels ↔ g∈leaves n row h := by
  constructor
  · intro hm
    obtain ⟨i,hi,hEq⟩:=Finset.mem_image.mp hm
    have hI : i<n:=(mem_leaves n row h i).mp hi |>.1
    have hIG:=hInj i hI g hg hEq
    simpa only [hIG] using hi
  · intro hm
    exact Finset.mem_image.mpr ⟨g,hm,rfl⟩

theorem current_label_mem (n row h g : ℕ) (labels : ℕ → ℕ)
    (hg : g∈leaves n row h) : labels g∈nodeLabels n row h labels:=Finset.mem_image.mpr ⟨g,hg,rfl⟩

theorem other_row_label_not_mem (n row other h g : ℕ) (labels : ℕ → ℕ)
    (hg : g∈leaves n row h) (hne : row≠other)
    (hInj : ∀ i<n,∀ j<n,labels i=labels j → i=j) :
    labels g∉nodeLabels n other h labels := by
  intro hm
  have hG : g<n:=(mem_leaves n row h g).mp hg |>.1
  have hOther:=(label_mem_iff n other h g labels hG hInj).mp hm
  exact Finset.disjoint_left.mp (same_level_disjoint n row other h hne) hg hOther

theorem insert_inter_of_mem (active S : Finset ℕ) (j : ℕ) (hJ : j∈S) :
    (insert j active)∩S=insert j (active∩S) := by
  ext x
  by_cases hx : x=j <;> simp [hx,hJ]

theorem insert_inter_of_not_mem (active S : Finset ℕ) (j : ℕ) (hJ : j∉S) :
    (insert j active)∩S=active∩S := by
  ext x
  by_cases hx : x=j <;> simp [hx,hJ]

end NLAFastL1TreeLabelSet
end
