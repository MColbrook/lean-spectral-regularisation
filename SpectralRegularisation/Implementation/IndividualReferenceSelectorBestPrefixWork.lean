module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorDefinitionsWork

@[expose] public section

/-! Exact least-index tie rule and natural weight sums, used by the actual
weight aggregation loop. Equal weights retain the earlier winner. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorBestPrefix

structure BestPrefix (f : ℕ → ℕ) (j best top : ℕ) : Prop where
  empty : j=0 → best=0 ∧ top=0
  bound : best<max 1 j
  maximum : ∀ i,i<j → f i ≤ top
  value : 0<j → f best=top
  earlier : ∀ i,i<best → f i<top

def sumBefore (f : ℕ → ℕ) (j : ℕ) : ℕ := ((List.range j).map f).sum

theorem initial_best (f : ℕ → ℕ) : BestPrefix f 0 0 0 := by
  constructor
  · intro _;exact ⟨rfl,rfl⟩
  · decide
  · intro i hi;omega
  · intro hi;omega
  · intro i hi;omega

theorem step {f : ℕ → ℕ} {j best top : ℕ} (h : BestPrefix f j best top) :
    BestPrefix f (j+1) (if top<f j then j else best) (max top (f j)) := by
  by_cases hNew : top<f j
  · rw [if_pos hNew,max_eq_right hNew.le]
    constructor
    · intro hi;omega
    · omega
    · intro i hi
      by_cases hOld : i<j
      · exact (h.maximum i hOld).trans hNew.le
      · have he : i=j:=by omega
        subst i
        exact le_rfl
    · intro _;rfl
    · intro i hi
      exact (h.maximum i hi).trans_lt hNew
  · have hSmall : f j ≤ top:=le_of_not_gt hNew
    rw [if_neg hNew,max_eq_left hSmall]
    constructor
    · intro hi;omega
    · have hb:=h.bound
      omega
    · intro i hi
      by_cases hOld : i<j
      · exact h.maximum i hOld
      · have he : i=j:=by omega
        subst i
        exact hSmall
    · intro _
      by_cases hj : j=0
      · obtain ⟨hb,ht⟩:=h.empty hj
        subst j
        subst best
        subst top
        omega
      · exact h.value (by omega)
    · exact h.earlier

theorem final {f : ℕ → ℕ} {n best top : ℕ} (hn : 1 ≤ n) (h : BestPrefix f n best top) :
    best<n ∧ (∀ i,i<n → f i ≤ f best) ∧ (∀ i,i<best → f i<f best) := by
  have hb:=h.bound
  have hv:=h.value (by omega)
  rw [Nat.max_eq_right hn] at hb
  exact ⟨hb,by simpa only [hv] using h.maximum,by simpa only [hv] using h.earlier⟩

theorem sumBefore_zero (f : ℕ → ℕ) : sumBefore f 0=0 := rfl

theorem sumBefore_succ (f : ℕ → ℕ) (j : ℕ) : sumBefore f (j+1)=sumBefore f j+f j := by
  simp [sumBefore,List.range_succ,List.map_append,List.sum_append]

end NLAIndividualReferenceSelectorBestPrefix
end
