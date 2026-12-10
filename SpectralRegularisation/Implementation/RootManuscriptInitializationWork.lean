module

public import SpectralRegularisation.Implementation.RootManuscriptContractWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! Exact input-memory decoding for the literal manuscript initialization.
The finite sum is discharged at its unique row-major address; no prepared
matrix words or runtime trace are supplied. The copied Contract definitions
and the old polynomial complex-word reader carry zero repeated proof credit.
-/
noncomputable section
set_option autoImplicit false
namespace NLARootManuscriptInitialization
open DeterministicSpectralRegularisation

theorem row_major_eq_iff {n : ℕ} (i j a b : Fin n) :
    i.val*n+j.val=a.val*n+b.val ↔ i=a ∧ j=b := by
  constructor
  · intro h
    have hi : i.val=a.val := by
      rcases lt_trichotomy i.val a.val with hlt|he|hgt
      · have hm : (i.val+1)*n≤a.val*n := Nat.mul_le_mul_right n (by omega)
        exfalso; nlinarith only [hm,j.isLt,h]
      · exact he
      · have hm : (a.val+1)*n≤ i.val*n := Nat.mul_le_mul_right n (by omega)
        exfalso; nlinarith only [hm,b.isLt,h]
    have hj : j.val=b.val := by rw [hi] at h; omega
    exact ⟨Fin.ext hi,Fin.ext hj⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem initialState_pc (n : ℕ) (A : CMatrix n) (δ : ℝ) :
    (initialState n A δ).pc=0 := rfl

theorem initialState_indices (n : ℕ) (A : CMatrix n) (δ : ℝ) (i : ℕ) :
    (initialState n A δ).indices i=if i=0 then n else 0 := rfl

theorem initialState_memory_zero (n : ℕ) (A : CMatrix n) (δ : ℝ) :
    (initialState n A δ).memory 0=(n:ℝ) := by simp [initialState]

theorem initialState_memory_one (n : ℕ) (A : CMatrix n) (δ : ℝ) :
    (initialState n A δ).memory 1=δ := by simp [initialState]

theorem initialState_memory_re {n : ℕ} (A : CMatrix n) (δ : ℝ) (i j : Fin n) :
    (initialState n A δ).memory (2+2*(i.val*n+j.val))=(A i j).re := by
  classical
  have hRe (a b : Fin n) :
      (2+2*(i.val*n+j.val)=2+2*(a.val*n+b.val)) ↔ a=i ∧ b=j := by
    constructor
    · intro h
      exact (row_major_eq_iff a b i j).mp (by omega)
    · rintro ⟨rfl,rfl⟩; rfl
  have hIm (a b : Fin n) : 2+2*(i.val*n+j.val)≠3+2*(a.val*n+b.val) := by omega
  change (if 2+2*(i.val*n+j.val)=0 then (n:ℝ) else
    if 2+2*(i.val*n+j.val)=1 then δ else _)=(A i j).re
  rw [if_neg (by omega),if_neg (by omega)]
  simp only [hRe,hIm,if_false]
  calc
    _ = ∑ a : Fin n, if a=i then (A a j).re else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a=i
      · subst a; simp
      · simp [h]
    _ = (A i j).re := by simp

theorem initialState_memory_im {n : ℕ} (A : CMatrix n) (δ : ℝ) (i j : Fin n) :
    (initialState n A δ).memory (3+2*(i.val*n+j.val))=(A i j).im := by
  classical
  have hRe (a b : Fin n) : 3+2*(i.val*n+j.val)≠2+2*(a.val*n+b.val) := by omega
  have hIm (a b : Fin n) :
      (3+2*(i.val*n+j.val)=3+2*(a.val*n+b.val)) ↔ a=i ∧ b=j := by
    constructor
    · intro h
      exact (row_major_eq_iff a b i j).mp (by omega)
    · rintro ⟨rfl,rfl⟩; rfl
  change (if 3+2*(i.val*n+j.val)=0 then (n:ℝ) else
    if 3+2*(i.val*n+j.val)=1 then δ else _)=(A i j).im
  rw [if_neg (by omega),if_neg (by omega)]
  simp only [hRe,hIm,if_false]
  calc
    _ = ∑ a : Fin n, if a=i then (A a j).im else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a=i
      · subst a; simp
      · simp [h]
    _ = (A i j).im := by simp

theorem readComplex_initialState {n : ℕ} (A : CMatrix n) (δ : ℝ) (i j : Fin n) :
    readComplex (initialState n A δ).memory 2 (i.val*n+j.val)=A i j := by
  apply Complex.ext
  · exact initialState_memory_re A δ i j
  · change (initialState n A δ).memory (2+2*(i.val*n+j.val)+1)=(A i j).im
    simpa only [show 2+2*(i.val*n+j.val)+1=3+2*(i.val*n+j.val) by omega] using
      initialState_memory_im A δ i j

theorem matrix_initialState (n : ℕ) (A : CMatrix n) (δ : ℝ) :
    (fun i j : Fin n => readComplex (initialState n A δ).memory 2 (i.val*n+j.val))=A := by
  funext i j
  exact readComplex_initialState A δ i j

theorem polynomial_readComplex_initialState {n : ℕ} (A : CMatrix n) (δ : ℝ)
    (i j : Fin n) :
    NLAPolynomialDegree.readComplex (initialState n A δ).memory 2 (i.val*n+j.val)=A i j := by
  exact readComplex_initialState A δ i j

theorem initialState_inputs (n : ℕ) (A : CMatrix n) (δ : ℝ) :
    (initialState n A δ).pc=0 ∧ (initialState n A δ).indices 0=n ∧
    (initialState n A δ).memory 0=(n:ℝ) ∧ (initialState n A δ).memory 1=δ ∧
    ∀ i j : Fin n, NLAPolynomialDegree.readComplex
      (initialState n A δ).memory 2 (i.val*n+j.val)=A i j := by
  exact ⟨rfl,by simp [initialState],initialState_memory_zero n A δ,
    initialState_memory_one n A δ,polynomial_readComplex_initialState A δ⟩

end NLARootManuscriptInitialization
end
