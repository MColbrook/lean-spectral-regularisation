module

public import SpectralRegularisation

@[expose] public section

/-! Exact real-word representation of complex values and complete-pair stores.
Indices in the sorting proof refer to whole complex words, including payload. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexSelectionMemory

def word (m : ℕ → ℝ) (base j : ℕ) : ℂ :=
  ⟨m (base+2*j),m (base+2*j+1)⟩

def putWord (m : ℕ → ℝ) (base j : ℕ) (z : ℂ) : ℕ → ℝ :=
  Function.update (Function.update m (base+2*j) z.re) (base+2*j+1) z.im

def swapMemory (m : ℕ → ℝ) (base i j : ℕ) : ℕ → ℝ :=
  putWord (putWord m base i (word m base j)) base j (word m base i)

theorem word_re (m : ℕ → ℝ) (base j : ℕ) :
    (word m base j).re=m (base+2*j) := rfl

theorem word_im (m : ℕ → ℝ) (base j : ℕ) :
    (word m base j).im=m (base+2*j+1) := rfl

theorem putWord_same (m : ℕ → ℝ) (base j : ℕ) (z : ℂ) :
    word (putWord m base j z) base j=z := by
  apply Complex.ext <;>
    simp [word,putWord,Function.update_of_ne (by omega : base+2*j≠base+2*j+1)]

theorem putWord_other (m : ℕ → ℝ) (base j : ℕ) (z : ℂ)
    (k : ℕ) (hne : k≠j) :
    word (putWord m base j z) base k=word m base k := by
  apply Complex.ext <;>
    simp [word,putWord,
      Function.update_of_ne (by omega : base+2*k≠base+2*j),
      Function.update_of_ne (by omega : base+2*k≠base+2*j+1),
      Function.update_of_ne (by omega : base+2*k+1≠base+2*j),
      Function.update_of_ne (by omega : base+2*k+1≠base+2*j+1)]

theorem putWord_outside (m : ℕ → ℝ) (base j : ℕ) (z : ℂ)
    (x : ℕ) (hr : x≠base+2*j) (hi : x≠base+2*j+1) :
    putWord m base j z x=m x := by
  simp [putWord,Function.update_of_ne hr,Function.update_of_ne hi]

theorem swapMemory_word (m : ℕ → ℝ) (base i j k : ℕ) :
    word (swapMemory m base i j) base k=
      if k=i then word m base j else if k=j then word m base i else word m base k := by
  unfold swapMemory
  by_cases hki : k=i
  · subst k
    by_cases hij : i=j
    · subst j
      simp [putWord_same]
    · rw [putWord_other _ _ _ _ _ hij,putWord_same]
      simp
  · by_cases hkj : k=j
    · subst k
      rw [putWord_same]
      simp [hki]
    · rw [putWord_other _ _ _ _ _ hkj,putWord_other _ _ _ _ _ hki]
      simp [hki,hkj]

theorem swapMemory_outside (m : ℕ → ℝ) (base n i j x : ℕ)
    (hi : i<n) (hj : j<n) (hx : x<base ∨ base+2*n≤x) :
    swapMemory m base i j x=m x := by
  unfold swapMemory
  rw [putWord_outside _ _ _ _ _ (by omega) (by omega),
    putWord_outside _ _ _ _ _ (by omega) (by omega)]

theorem word_eq_of_prefix (m mm : ℕ → ℝ) (base n : ℕ)
    (he : ∀ x,x<base+2*n → mm x=m x) (j : ℕ) (hj : j<n) :
    word mm base j=word m base j := by
  apply Complex.ext
  · exact he _ (by omega)
  · exact he _ (by omega)

end NLAComplexSelectionMemory
end
