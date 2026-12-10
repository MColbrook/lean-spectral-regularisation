module

public import SpectralRegularisation

@[expose] public section

/-! Ordinary complex input words and exact interleaved projection writes.
The recursive memory function specifies the already executed stores; it is
not a runtime input or an uncharged array-preparation operation. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexProjectionMemory

def ReadsComplex (memory : ℕ → ℝ) (source : ℕ) (xs : List ℂ) : Prop :=
  ∀ j  <  xs.length, memory (source+2*j)=(xs.getD j 0).re ∧
    memory (source+2*j+1)=(xs.getD j 0).im

def storePair (memory : ℕ → ℝ) (realAddress imagAddress : ℕ) (z : ℂ) : ℕ → ℝ :=
  Function.update (Function.update memory realAddress z.re) imagAddress z.im

def projectedMemory (memory : ℕ → ℝ) (realBase imagBase : ℕ) (xs : List ℂ) : ℕ → (ℕ → ℝ)
  | 0 => memory
  | j+1 => storePair (projectedMemory memory realBase imagBase xs j)
      (realBase+j) (imagBase+j) (xs.getD j 0)

theorem storePair_re (memory : ℕ → ℝ) (realAddress imagAddress : ℕ) (z : ℂ)
    (h : realAddress ≠ imagAddress) : storePair memory realAddress imagAddress z realAddress=z.re := by
  simp [storePair,h]

theorem storePair_im (memory : ℕ → ℝ) (realAddress imagAddress : ℕ) (z : ℂ) :
    storePair memory realAddress imagAddress z imagAddress=z.im := by
  simp [storePair]

theorem storePair_outside (memory : ℕ → ℝ) (realAddress imagAddress : ℕ) (z : ℂ)
    (x : ℕ) (hR : x ≠ realAddress) (hI : x ≠ imagAddress) :
    storePair memory realAddress imagAddress z x=memory x := by
  simp [storePair,hR,hI]

theorem projected_outside (memory : ℕ → ℝ) (realBase imagBase : ℕ) (xs : List ℂ)
    (count x : ℕ) (hR : x < realBase ∨ realBase+count ≤ x)
    (hI : x < imagBase ∨ imagBase+count ≤ x) :
    projectedMemory memory realBase imagBase xs count x=memory x := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [projectedMemory,storePair_outside _ _ _ _ x (by omega) (by omega)]
    exact ih (by omega) (by omega)

theorem projected_re (memory : ℕ → ℝ) (realBase imagBase : ℕ) (xs : List ℂ)
    (count : ℕ) (hCount : count ≤ xs.length)
    (hSeparate : realBase+xs.length ≤ imagBase ∨ imagBase+xs.length ≤ realBase)
    (j : ℕ) (hj : j < count) :
    projectedMemory memory realBase imagBase xs count (realBase+j)=(xs.getD j 0).re := by
  induction count generalizing j with
  | zero => omega
  | succ count ih =>
    rw [projectedMemory]
    by_cases h : j=count
    · subst j
      apply storePair_re
      rcases hSeparate with hS|hS  <;> omega
    · rw [storePair_outside _ _ _ _ _ (by omega) (by rcases hSeparate with hS|hS  <;> omega)]
      exact ih (by omega) j (by omega)

theorem projected_im (memory : ℕ → ℝ) (realBase imagBase : ℕ) (xs : List ℂ)
    (count : ℕ) (hCount : count ≤ xs.length)
    (hSeparate : realBase+xs.length ≤ imagBase ∨ imagBase+xs.length ≤ realBase)
    (j : ℕ) (hj : j < count) :
    projectedMemory memory realBase imagBase xs count (imagBase+j)=(xs.getD j 0).im := by
  induction count generalizing j with
  | zero => omega
  | succ count ih =>
    rw [projectedMemory]
    by_cases h : j=count
    · subst j
      exact storePair_im _ _ _ _
    · rw [storePair_outside _ _ _ _ _ (by rcases hSeparate with hS|hS  <;> omega) (by omega)]
      exact ih (by omega) j (by omega)

theorem source_address_outside (source destination n written j part : ℕ)
    (h : destination+n ≤ source ∨ source+2*n ≤ destination)
    (hW : written ≤ n) (hJ : j < n) (hPart : part < 2) :
    source+2*j+part < destination ∨ destination+written ≤ source+2*j+part := by
  rcases h with h|h
  · right;omega
  · left;omega

theorem projected_preserves_source (memory : ℕ → ℝ) (source realBase imagBase : ℕ)
    (xs : List ℂ) (written : ℕ) (hW : written ≤ xs.length)
    (hR : realBase+xs.length ≤ source ∨ source+2*xs.length ≤ realBase)
    (hI : imagBase+xs.length ≤ source ∨ source+2*xs.length ≤ imagBase)
    (hRead : ReadsComplex memory source xs) :
    ReadsComplex (projectedMemory memory realBase imagBase xs written) source xs := by
  intro j hj
  constructor
  · rw [projected_outside _ _ _ _ written _
      (by simpa using source_address_outside source realBase xs.length written j 0 hR hW hj (by omega))
      (by simpa using source_address_outside source imagBase xs.length written j 0 hI hW hj (by omega))]
    exact (hRead j hj).1
  · rw [projected_outside _ _ _ _ written _
      (source_address_outside source realBase xs.length written j 1 hR hW hj (by omega))
      (source_address_outside source imagBase xs.length written j 1 hI hW hj (by omega))]
    exact (hRead j hj).2

end NLAComplexProjectionMemory
end
