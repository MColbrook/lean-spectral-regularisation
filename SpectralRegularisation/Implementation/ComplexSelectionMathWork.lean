module

public import SpectralRegularisation

@[expose] public section

/-! Selection by comparisons of real parts, carrying the complete complex value.
The definitions model the loop counters and transpositions; they do not assume
an ordering, a permutation witness, or a precomputed sorting trace. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexSelectionMath

def minimumIndex (a : ℕ → ℂ) (start : ℕ) : ℕ → ℕ
  | 0 => start
  | k+1 => let m:=minimumIndex a start k
           if (a (start+k+1)).re < (a m).re then start+k+1 else m

def swapValues (a : ℕ → ℂ) (i j k : ℕ) : ℂ :=
  if k=i then a j else if k=j then a i else a k

def selectionStep (a : ℕ → ℂ) (n k : ℕ) : ℕ → ℂ :=
  swapValues a k (minimumIndex a k (n-k-1))

def selection (a : ℕ → ℂ) (n : ℕ) : ℕ → ℕ → ℂ
  | 0 => a
  | k+1 => selectionStep (selection a n k) n k

def OrderedPrefix (a : ℕ → ℂ) (n k : ℕ) : Prop :=
  ∀ i j, i<k → i≤j → j<n → (a i).re≤(a j).re

theorem minimumIndex_bounds (a : ℕ → ℂ) (start k : ℕ) :
    start≤minimumIndex a start k ∧ minimumIndex a start k≤start+k := by
  induction k with
  | zero => simp [minimumIndex]
  | succ k ih =>
    simp only [minimumIndex]
    split_ifs <;> omega

theorem minimumIndex_minimal (a : ℕ → ℂ) (start k j : ℕ)
    (hstart : start≤j) (hj : j≤start+k) :
    (a (minimumIndex a start k)).re≤(a j).re := by
  induction k with
  | zero =>
    have he : j=start := by omega
    subst j
    simp [minimumIndex]
  | succ k ih =>
    by_cases he : j=start+k+1
    · subst j
      simp only [minimumIndex]
      split_ifs with h
      · exact le_rfl
      · exact le_of_not_gt h
    · have hsmall : j≤start+k := by omega
      have hold:=ih hsmall
      simp only [minimumIndex]
      split_ifs with h
      · exact le_trans h.le hold
      · exact hold

theorem swapValues_equiv (a : ℕ → ℂ) (i j k : ℕ) :
    swapValues a i j k=a (Equiv.swap i j k) := by
  classical
  simp only [swapValues,Equiv.swap_apply_def]
  split_ifs <;> rfl

theorem selectionStep_ordered (a : ℕ → ℂ) (n k : ℕ) (hk : k<n)
    (hold : OrderedPrefix a n k) :
    OrderedPrefix (selectionStep a n k) n (k+1) := by
  let m:=minimumIndex a k (n-k-1)
  have hmb:=minimumIndex_bounds a k (n-k-1)
  have hkm : k≤m := hmb.1
  have hmn : m<n := by dsimp [m]; omega
  have hmin (j : ℕ) (hkj : k≤j) (hjn : j<n) : (a m).re≤(a j).re := by
    exact minimumIndex_minimal a k (n-k-1) j hkj (by omega)
  intro i j hik hij hjn
  change (swapValues a k m i).re≤(swapValues a k m j).re
  by_cases hi : i<k
  · have hikn : i≠k := by omega
    have him : i≠m := by omega
    simp only [swapValues,if_neg hikn,if_neg him]
    by_cases hjk : j=k
    · simp only [hjk,if_pos rfl]
      exact hold i m hi (by omega) hmn
    · simp only [if_neg hjk]
      by_cases hjm : j=m
      · simp only [hjm,if_pos rfl]
        exact hold i k hi (by omega) hk
      · simp only [if_neg hjm]
        exact hold i j hi hij hjn
  · have hei : i=k := by omega
    subst i
    simp only [swapValues,if_pos rfl]
    by_cases hjk : j=k
    · simp only [hjk,if_pos rfl]
      exact le_rfl
    · simp only [if_neg hjk]
      by_cases hjm : j=m
      · simp only [hjm,if_pos rfl]
        exact hmin k le_rfl hk
      · simp only [if_neg hjm]
        exact hmin j hij hjn

theorem selection_ordered (a : ℕ → ℂ) (n k : ℕ) (hk : k≤n) :
    OrderedPrefix (selection a n k) n k := by
  induction k with
  | zero => intro i j hi; omega
  | succ k ih =>
    exact selectionStep_ordered (selection a n k) n k (by omega) (ih (by omega))

theorem selection_permutation (a : ℕ → ℂ) (n k : ℕ) :
    ∃ σ : Equiv.Perm ℕ,∀ j,selection a n k j=a (σ j) := by
  classical
  induction k with
  | zero => exact ⟨Equiv.refl ℕ,fun j=>rfl⟩
  | succ k ih =>
    obtain ⟨σ,hσ⟩:=ih
    let m:=minimumIndex (selection a n k) k (n-k-1)
    refine ⟨(Equiv.swap k m).trans σ,?_⟩
    intro j
    change swapValues (selection a n k) k m j=a (σ (Equiv.swap k m j))
    rw [swapValues_equiv,hσ]

theorem selection_monotone (a : ℕ → ℂ) (n : ℕ) :
    Monotone (fun i : Fin n=>(selection a n n i).re) := by
  intro i j hij
  exact selection_ordered a n n le_rfl i j i.isLt hij j.isLt

theorem selection_finite_permutation (a : ℕ → ℂ) (n k : ℕ) (hk : k≤n) :
    ∃ σ : Equiv.Perm (Fin n),∀ j : Fin n,selection a n k j=a (σ j) := by
  classical
  induction k with
  | zero => exact ⟨Equiv.refl (Fin n),fun j=>rfl⟩
  | succ k ih =>
    obtain ⟨σ,hσ⟩:=ih (by omega)
    have hkn : k<n := by omega
    let m:=minimumIndex (selection a n k) k (n-k-1)
    have hmb:=minimumIndex_bounds (selection a n k) k (n-k-1)
    have hmn : m<n := by dsimp [m]; omega
    let kk : Fin n:=⟨k,hkn⟩
    let mm : Fin n:=⟨m,hmn⟩
    refine ⟨(Equiv.swap kk mm).trans σ,?_⟩
    intro j
    have hv : Equiv.swap k m j.val=(Equiv.swap kk mm j).val := by
      simp only [Equiv.swap_apply_def]
      by_cases hjk : j.val=k
      · have he : j=kk := Fin.ext hjk
        subst j
        simp [kk,mm,hjk]
      · have hjkk : j≠kk := by intro he; exact hjk (congrArg Fin.val he)
        by_cases hjm : j.val=m
        · have he : j=mm := Fin.ext hjm
          subst j
          simp [kk,mm,hjm,hjk,hjkk]
        · have hjmm : j≠mm := by intro he; exact hjm (congrArg Fin.val he)
          simp [hjk,hjm,hjkk,hjmm]
    change swapValues (selection a n k) k m j.val=a (σ (Equiv.swap kk mm j))
    rw [swapValues_equiv,hv,hσ]

end NLAComplexSelectionMath
end
