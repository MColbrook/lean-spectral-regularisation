module

public import SpectralRegularisation.Implementation.FastL1SortedSceneWork

@[expose] public section

/-! Filtered sorted-rank images are exactly filtered original labels.
Only the two lookup conclusions already derived from generation and
sorting are consumed; duplicate coordinate values cause no ambiguity. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SceneImageMath
open NLAFastL1Record NLAFastL1TreeNodes

def imageWhere (xs : List Record) (labels : ℕ → ℕ) (p : Record → Prop) [DecidablePred p] : Finset ℕ:=
  ((Finset.range xs.length).filter (fun g=>p (xs.getD g defaultRecord))).image labels

theorem imageWhere_original (n : ℕ) (make : ℕ → Record) (xs : List Record) (labels : ℕ → ℕ)
    (p : Record → Prop) [DecidablePred p]
    (hRanks : ∀ g,g<xs.length → labels g<n ∧ xs.getD g defaultRecord=make (labels g))
    (hOriginal : ∀ j,j<n → ∃ g,g<xs.length ∧ labels g=j ∧ xs.getD g defaultRecord=make j) :
    imageWhere xs labels p=(Finset.range n).filter (fun j=>p (make j)) := by
  ext j
  constructor
  · intro hj
    obtain ⟨g,hg,hLabel⟩:=Finset.mem_image.mp hj
    obtain ⟨hRange,hP⟩:=Finset.mem_filter.mp hg
    have hG : g<xs.length:=Finset.mem_range.mp hRange
    obtain ⟨hBound,hRecord⟩:=hRanks g hG
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_range.mpr (by simpa only [hLabel] using hBound)
    · rw [hRecord,hLabel] at hP
      exact hP
  · intro hj
    obtain ⟨hRange,hP⟩:=Finset.mem_filter.mp hj
    obtain ⟨g,hg,hLabel,hRecord⟩:=hOriginal j (Finset.mem_range.mp hRange)
    apply Finset.mem_image.mpr
    exact ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg,by rw [hRecord];exact hP⟩,hLabel⟩

theorem imageWhere_mem_original (n : ℕ) (make : ℕ → Record) (xs : List Record) (labels : ℕ → ℕ)
    (p : Record → Prop) [DecidablePred p]
    (hRanks : ∀ g,g<xs.length → labels g<n ∧ xs.getD g defaultRecord=make (labels g))
    (hOriginal : ∀ j,j<n → ∃ g,g<xs.length ∧ labels g=j ∧ xs.getD g defaultRecord=make j)
    (q : ℕ) : q∈imageWhere xs labels p ↔ q<n ∧ p (make q) := by
  rw [imageWhere_original n make xs labels p hRanks hOriginal]
  simp only [Finset.mem_filter,Finset.mem_range]

end NLAFastL1SceneImageMath
end
