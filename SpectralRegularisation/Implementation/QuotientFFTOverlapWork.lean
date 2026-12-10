module

public import SpectralRegularisation.Implementation.QuotientFFTBlockPackingWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTOverlap
open scoped BigOperators
open NLAQuotientFFTCoefficientCodec NLAQuotientFFTBlockPacking
variable {R : Type*} [CommRing R]

def overlapDecoded (q b D : ℕ) (out : ℕ → ℕ → R) (j : ℕ) : R :=
  ∑t ∈ Finset.range q,if t*b ≤ j ∧ j-t*b < D then out t (j-t*b) else 0

theorem substitution_coeff (q b : ℕ) (p : Polynomial (Polynomial R))
    (hp : p.degree < (q:WithBot ℕ)) (j : ℕ) :
    (p.eval (Polynomial.X^b)).coeff j=
      ∑t ∈ Finset.range q,if t*b ≤ j then (p.coeff t).coeff (j-t*b) else 0 := by
  conv_lhs => rw [←prefixPolynomial_recover q p hp]
  simp only [prefixPolynomial,Polynomial.eval_finsetSum,Polynomial.eval_monomial,
    Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro t ht
  rw [←pow_mul,Nat.mul_comm b t,mul_comm (p.coeff t),Polynomial.coeff_X_pow_mul']

theorem block_product_outer_degree (m b : ℕ) (a c : ℕ → R) :
    ((packedPolynomial m b a)*(packedPolynomial m b c)).degree < ((2*m-1:ℕ):WithBot ℕ) :=
  (Polynomial.degree_lt_iff_coeff_zero _ (2*m-1)).mpr
    (fun j hj=>prefix_product_last_zero m (blockPolynomial b a) (blockPolynomial b c) j (by omega))

/-- Overlap-add of the recovered length-2b blocks is the ordinary product.
The final, identically-zero block is omitted from the decoding loop. -/
theorem overlap_ordinary_product (m b : ℕ) (a c : ℕ → R) (out : ℕ → ℕ → R)
    (hout : ∀t,t < 2*m-1 → ∀i,i < 2*b →
      out t i=(((packedPolynomial m b a)*(packedPolynomial m b c)).coeff t).coeff i)
    (j : ℕ) :
    overlapDecoded (2*m-1) b (2*b) out j=
      ((prefixPolynomial (m*b) a)*(prefixPolynomial (m*b) c)).coeff j := by
  rw [←packed_product_eval]
  rw [substitution_coeff (2*m-1) b _ (block_product_outer_degree m b a c) j]
  unfold overlapDecoded
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hj : t*b ≤ j
  · rw [ite_eq_left hj]
    by_cases hd : j-t*b < 2*b
    · rw [ite_eq_left ⟨hj,hd⟩,hout t (Finset.mem_range.mp ht) _ hd]
    · rw [ite_eq_right (by omega : ¬(t*b ≤ j ∧ j-t*b < 2*b))]
      exact (block_product_high_zero m b a c t (j-t*b) (by omega)).symm
  · rw [ite_eq_right hj,ite_eq_right (by omega : ¬(t*b ≤ j ∧ j-t*b < 2*b))]

theorem overlap_outside (m b : ℕ) (out : ℕ → ℕ → R) (j : ℕ) (hj : 2*(m*b) ≤ j) :
    overlapDecoded (2*m-1) b (2*b) out j=0 := by
  unfold overlapDecoded
  apply Finset.sum_eq_zero
  intro t ht
  rw [ite_eq_right]
  intro h
  have ht2 : t+2 ≤ 2*m:=by have ht':=Finset.mem_range.mp ht;omega
  have hmul:=Nat.mul_le_mul_right b ht2
  have hdecomp : j=(j-t*b)+t*b:=(Nat.sub_add_cancel h.1).symm
  nlinarith

end NLAQuotientFFTOverlap
