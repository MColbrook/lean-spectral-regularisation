module

public import SpectralRegularisation.Implementation.PhaseNodeCallerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseExclusionFlags
open NLAScalarNodeAvoidance

def extendExclusions (E : Finset ℕ) (q flag : ℕ) : Finset ℕ :=
  if flag=0 then E else insert q E

def FlagWords (M base : ℕ) (E : Finset ℕ) (memory : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, j≤M → memory (base+j)=if j∈E then 1 else 0

def UnmarkedPass (D : ℝ) (M count : ℕ) (a b : ℕ → ℂ) (E : Finset ℕ) : Prop :=
  ∀ i : ℕ, i<count → ∀ j : ℕ, j≤M → j∉E →
    trialThreshold D (a i)≤‖trialValue D j (a i) (b i)‖

theorem extend_subset (E : Finset ℕ) (q flag : ℕ) : E⊆extendExclusions E q flag := by
  intro j hj
  by_cases h : flag=0
  · simpa [extendExclusions,h] using hj
  · simp [extendExclusions,h,hj]

theorem extend_card (E : Finset ℕ) (q flag : ℕ) :
    (extendExclusions E q flag).card≤E.card+1 := by
  by_cases hz : flag=0
  · simp [extendExclusions,hz]
  · by_cases hq : q∈E
    · simp [extendExclusions,hz,hq]
    · simp [extendExclusions,hz,hq]

theorem zero_words (M base : ℕ) (memory : ℕ → ℝ)
    (h : ∀ j : ℕ, j≤M → memory (base+j)=0) : FlagWords M base ∅ memory := by
  intro j hj
  simpa using h j hj

theorem update_words (M base q flag : ℕ) (E : Finset ℕ) (memory : ℕ → ℝ)
    (hwords : FlagWords M base E memory) :
    FlagWords M base (extendExclusions E q flag)
      (if flag=0 then memory else Function.update memory (base+q) 1) := by
  intro j hj
  by_cases hz : flag=0
  · simpa [extendExclusions,hz] using hwords j hj
  · by_cases hq : j=q
    · subst j
      simp [extendExclusions,hz]
    · have haddr : base+j≠base+q := by omega
      simpa [extendExclusions,hz,Function.update_of_ne haddr,hq] using hwords j hj

theorem unmarked_next (D : ℝ) (M count q flag : ℕ) (a b : ℕ → ℂ) (E : Finset ℕ)
    (hprev : UnmarkedPass D M count a b E)
    (hnode : ∀ j : ℕ, j≤M → (j≠q ∨ flag=0) →
      trialThreshold D (a count)≤‖trialValue D j (a count) (b count)‖) :
    UnmarkedPass D M (count+1) a b (extendExclusions E q flag) := by
  intro i hi j hj hnot
  by_cases hic : i=count
  · subst i
    apply hnode j hj
    by_cases hz : flag=0
    · exact Or.inr hz
    · apply Or.inl
      intro heq
      subst j
      exact hnot (by simp [extendExclusions,hz])
  · apply hprev i (by omega) j hj
    intro hmem
    exact hnot (extend_subset E q flag hmem)

theorem exists_unmarked (M count : ℕ) (E : Finset ℕ)
    (hcard : E.card≤count) (hcount : count<M+1) :
    ∃ j : ℕ, j≤M ∧ j∉E := by
  by_contra h
  have hsub : Finset.range (M+1)⊆E := by
    intro j hj
    by_contra hn
    exact h ⟨j,by have := Finset.mem_range.mp hj;omega,hn⟩
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  omega

theorem zero_flag_passes (D : ℝ) (M count base : ℕ) (a b : ℕ → ℂ)
    (E : Finset ℕ) (memory : ℕ → ℝ)
    (hwords : FlagWords M base E memory) (hpasses : UnmarkedPass D M count a b E)
    (j : ℕ) (hj : j≤M) (hzero : memory (base+j)=0) :
    ∀ i : ℕ, i<count → trialThreshold D (a i)≤‖trialValue D j (a i) (b i)‖ := by
  have hnot : j∉E := by
    intro hmem
    have hw:=hwords j hj
    simp only [if_pos hmem] at hw
    linarith
  intro i hi
  exact hpasses i hi j hj hnot

end NLAPhaseExclusionFlags
