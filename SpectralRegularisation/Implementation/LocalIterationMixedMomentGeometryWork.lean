module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentExecutionDataWork

@[expose] public section

/-! Exact raw table addresses, finite word translations and the honest
quadratic contraction clock. Source aliases and zero dimensions remain. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentGeometry
open NLALocalIterationMixedMomentExecutionData NLALocalIterationMixedMomentProgram
open NLAPolynomialDegree
open scoped BigOperators

theorem layout (n m B : ℕ) : B ≤ conjugateBase n B ∧ conjugateBase n B ≤ productBase n m B ∧
    productBase n m B ≤ pairingBase n m B ∧ pairingBase n m B ≤ finalEnd n m B ∧
    finalEnd n m B=B+2*n+4*m+2 := by
  unfold finalEnd pairingBase productBase conjugateBase
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  ring

theorem row_end (n k base B t : ℕ) (ht : t<n) (hs : base+2*(n*k) ≤ B) :
    base+2*k*t+2*k ≤ B := by
  have h:=Nat.mul_le_mul_left (2*k) (Nat.succ_le_of_lt ht)
  nlinarith only [h,hs]

theorem output_end (n B t : ℕ) (ht : t<n) : B+2*t+2 ≤ conjugateBase n B := by
  unfold conjugateBase
  omega

theorem row_entry_end (n m base B t j : ℕ) (ht : t<n) (hj : j<m)
    (hs : base+2*(n*m) ≤ B) : base+2*(m*t+j)+2 ≤ B := by
  have h:=row_end n m base B t ht hs
  nlinarith only [h,hj]

theorem matrix_entry_end (n m base B t j l : ℕ) (ht : t<n) (hj : j<m) (hl : l<m)
    (hs : base+2*(n*(m*m)) ≤ B) : base+2*((m*m)*t+m*j+l)+2 ≤ B := by
  have h:=row_end n (m*m) base B t ht hs
  have hjm:=Nat.mul_le_mul_left m (Nat.succ_le_of_lt hj)
  nlinarith only [h,hjm,hl]

theorem complex_prefix (old new : ℕ → ℝ) (B base j : ℕ)
    (hm : ∀ a : ℕ,a < B → new a=old a) (he : base+2*j+2 ≤ B) :
    readComplex new base j=readComplex old base j := by
  apply Complex.ext
  · exact hm _ (by omega)
  · exact hm _ (by omega)

theorem complex_slot (memory : ℕ → ℝ) (base j : ℕ) :
    readComplex memory (base+2*j) 0=readComplex memory base j := by simp [readComplex]

theorem complex_row (memory : ℕ → ℝ) (base k t j : ℕ) :
    readComplex memory (base+2*k*t) j=readComplex memory base (k*t+j) := by
  simp [readComplex,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem product_entry (m C G t j : ℕ) (memory : ℕ → ℝ) :
    NLAGeneralRectangularProductWords.entryValue memory 1 m (G+2*(m*m)*t) (C+2*m*t) j 0=
      ∑ l : Fin m,readComplex memory G ((m*m)*t+m*j+l.val)*readComplex memory C (m*t+l.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ=>
    readComplex memory G ((m*m)*t+m*j+l)*readComplex memory C (m*t+l))]
  unfold NLAGeneralRectangularProductWords.entryValue
  apply Finset.sum_congr rfl
  intro l _
  simp only [Nat.mul_one,Nat.add_zero]
  rw [complex_row memory G (m*m) t (j*m+l),complex_row memory C m t l]
  have hIndex : (m*m)*t+(j*m+l)=(m*m)*t+m*j+l:=by ring
  rw [hIndex]

theorem quadratic_sum (m C G t : ℕ) (memory : ℕ → ℝ) :
    (∑ j∈Finset.range m,star (readComplex memory C (m*t+j))*
      (∑ l : Fin m,readComplex memory G ((m*m)*t+m*j+l.val)*readComplex memory C (m*t+l.val)))=
      rowForm m C G t memory := by
  unfold rowForm
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>∑ l : Fin m,
    star (readComplex memory C (m*t+j))*readComplex memory G ((m*m)*t+m*j+l.val)*
      readComplex memory C (m*t+l.val))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem rowForm_prefix (n m C G B t : ℕ) (old new : ℕ → ℝ) (ht : t<n)
    (hC : C+2*(n*m) ≤ B) (hG : G+2*(n*(m*m)) ≤ B)
    (hm : ∀ a : ℕ,a < B → new a=old a) : rowForm m C G t new=rowForm m C G t old := by
  unfold rowForm
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [complex_prefix old new B C (m*t+j.val) hm (row_entry_end _ _ _ _ _ _ ht j.isLt hC),
    complex_prefix old new B G ((m*m)*t+m*j.val+l.val) hm (matrix_entry_end _ _ _ _ _ _ _ ht j.isLt l.isLt hG),
    complex_prefix old new B C (m*t+l.val) hm (row_entry_end _ _ _ _ _ _ ht l.isLt hC)]

theorem clock_quadratic (n m : ℕ) : clock n m ≤ 1000*(n+1)*(m+1)^2 := by
  have hb : bodyBound m+2 ≤ 108*(m+1)^2 := by unfold bodyBound;nlinarith
  have hn:=Nat.mul_le_mul_left n hb
  have hq : 1 ≤ (m+1)^2:=by nlinarith
  have hc:=Nat.mul_le_mul_left 61 hq
  change n*(bodyBound m+2)+61 ≤ 1000*(n+1)*(m+1)^2
  calc
    n*(bodyBound m+2)+61 ≤ n*(108*(m+1)^2)+61*(m+1)^2:=Nat.add_le_add hn (by simpa using hc)
    _=(108*n+61)*(m+1)^2:=by ring
    _ ≤ 1000*(n+1)*(m+1)^2:=Nat.mul_le_mul_right _ (by omega)

end NLALocalIterationMixedMomentGeometry
end
