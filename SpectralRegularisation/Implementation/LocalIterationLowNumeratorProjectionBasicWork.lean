module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorProjectionDataWork

@[expose] public section

/-! Exact finite projection algebra, including dependent/zero columns.
No nonzero denominator is assumed when a column's square is zero. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorFactorization
open NLALocalIterationMixedMomentContraction
open scoped BigOperators

theorem columnSquare_nonneg {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (j : Fin r) :
    0 <= columnSquare U j := Finset.sum_nonneg (fun i _=>Complex.normSq_nonneg (U i j))

theorem columnSquare_eq_zero_iff {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (j : Fin r) :
    columnSquare U j=0 ↔ ∀ i,U i j=0 := by
  constructor
  · intro hz i
    change (∑ k,Complex.normSq (U k j))=0 at hz
    have h:=(Finset.sum_eq_zero_iff_of_nonneg (fun k _=>Complex.normSq_nonneg (U k j))).mp hz i (Finset.mem_univ i)
    simpa only [Complex.normSq_eq_zero,Pi.zero_apply] using h
  · intro h
    simp [columnSquare,h]

theorem vectorSquare_nonneg {d : ℕ} (v : Fin d → ℂ) : 0 <= vectorSquare v :=
  Finset.sum_nonneg (fun i _=>Complex.normSq_nonneg (v i))

theorem vectorSquare_eq_zero_iff {d : ℕ} (v : Fin d → ℂ) : vectorSquare v=0 ↔ v=0 := by
  constructor
  · intro hz
    funext i
    change (∑ k,Complex.normSq (v k))=0 at hz
    have h:=(Finset.sum_eq_zero_iff_of_nonneg (fun k _=>Complex.normSq_nonneg (v k))).mp hz i (Finset.mem_univ i)
    simpa only [Complex.normSq_eq_zero,Pi.zero_apply] using h
  · rintro rfl
    simp [vectorSquare]

theorem vectorSquare_pos_iff {d : ℕ} (v : Fin d → ℂ) : 0 < vectorSquare v ↔ v≠0 := by
  rw [lt_iff_le_and_ne]
  simp only [vectorSquare_nonneg,true_and,ne_eq,eq_comm,vectorSquare_eq_zero_iff]

theorem vectorPairing_sub_right {d : ℕ} (u v w : Fin d → ℂ) :
    vectorPairing u (v-w)=vectorPairing u v-vectorPairing u w := by
  simp [vectorPairing,mul_sub,Finset.sum_sub_distrib]

theorem vectorPairing_conj_symm {d : ℕ} (u v : Fin d → ℂ) :
    star (vectorPairing u v)=vectorPairing v u := by
  simp only [vectorPairing,star_sum,star_mul,star_star]

theorem vectorPairing_div_right {d : ℕ} (u v : Fin d → ℂ) (D : ℂ) :
    vectorPairing u (fun i=>v i/D)=vectorPairing u v/D := by
  simp only [vectorPairing,mul_div_assoc,Finset.sum_div]

theorem vectorPairing_matApply {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ)
    (hOrthogonal : ∀ i j,i≠j → columnPairing U i j=0) (a : Fin r → ℂ) (k : Fin r) :
    vectorPairing (fun i=>U i k) (matApply U a)=(columnSquare U k : ℂ)*a k := by
  have hExpand : vectorPairing (fun i=>U i k) (matApply U a)=∑ j,columnPairing U k j*a j := by
    simp only [vectorPairing,matApply,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    unfold columnPairing
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hExpand,Finset.sum_eq_single k]
  · rw [columnPairing_self]
  · intro j _ hjk
    rw [hOrthogonal k j hjk.symm,zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ k))

end NLALocalIterationLowNumeratorFactorization
end
