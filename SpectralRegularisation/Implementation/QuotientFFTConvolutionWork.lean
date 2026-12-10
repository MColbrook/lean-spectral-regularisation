module

public import SpectralRegularisation.Implementation.QuotientFFTOrthogonalityWork
public import SpectralRegularisation.Implementation.QuotientFFTCoefficientCodecWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTConvolution
open scoped BigOperators
open NLAQuotientFFTOrthogonality NLAQuotientFFTCoefficientCodec
variable {R : Type*} [CommRing R]

def reversedIndex (n t : ℕ) : ℕ := if t=0 then 0 else n-t

theorem reversedIndex_lt (n t : ℕ) (hn : 0 < n) (ht : t < n) : reversedIndex n t < n := by
  unfold reversedIndex
  split_ifs <;> omega

theorem transform_reversed (n : ℕ) (w : R) (hw : w^n=1) (a : ℕ → R) (t : ℕ) :
    transform n w a (reversedIndex n t)=inverseRaw n w a t := by
  unfold reversedIndex inverseRaw transform
  split_ifs with ht
  · subst t
    simp only [Nat.sub_zero,Nat.mul_zero,pow_zero,mul_one]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show i*n=n*i by ring,pow_mul w n i,hw,one_pow,mul_one]
  · rfl

/-- The inverse uses a second forward transform followed by index reversal.
The formal root is never inverted by an arithmetic primitive. -/
theorem forward_twice (ell : ℕ) (w : R) (hw : w^(2^ell)= -1)
    (a : ℕ → R) (t : ℕ) (ht : t < 2^(ell+1)) :
    transform (2^(ell+1)) w (transform (2^(ell+1)) w a)
      (reversedIndex (2^(ell+1)) t)=((2^(ell+1):ℕ):R)*a t := by
  rw [transform_reversed _ _ (period_from_half ell w hw)]
  exact inverse_transform ell w hw a t ht

theorem scaled_forward_twice (ell : ℕ) (w u : R) (hw : w^(2^ell)= -1)
    (hu : u*((2^(ell+1):ℕ):R)=1) (a : ℕ → R) (t : ℕ) (ht : t < 2^(ell+1)) :
    u*transform (2^(ell+1)) w (transform (2^(ell+1)) w a)
      (reversedIndex (2^(ell+1)) t)=a t := by
  rw [forward_twice ell w hw a t ht,←mul_assoc,hu,one_mul]

theorem transform_prefix_ext (n : ℕ) (w : R) (a b : ℕ → R)
    (h : ∀i,i < n → a i=b i) (j : ℕ) : transform n w a j=transform n w b j := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem prefixPolynomial_eval (n : ℕ) (w : R) (a : ℕ → R) (j : ℕ) :
    (prefixPolynomial n a).eval (w^j)=transform n w a j := by
  simp only [prefixPolynomial,Polynomial.eval_finset_sum,Polynomial.eval_monomial,transform]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←pow_mul,Nat.mul_comm j i]

/-- Zero padding makes the transformed pointwise product the transform of
the ordinary block convolution, without a cyclic-wrap assumption. -/
theorem transformed_product (m n : ℕ) (hmn : 2*m ≤ n) (w : R) (a b : ℕ → R)
    (A B : ℕ → R) (hA : ∀i,i < n → A i=if i < m then a i else 0)
    (hB : ∀i,i < n → B i=if i < m then b i else 0) (j : ℕ) :
    transform n w A j*transform n w B j=
      transform n w ((prefixPolynomial m a)*(prefixPolynomial m b)).coeff j := by
  have hpa : prefixPolynomial n A=prefixPolynomial m a := by
    ext i
    rw [prefixPolynomial_coeff,prefixPolynomial_coeff]
    by_cases hi : i < n
    · rw [ite_eq_left hi,hA i hi]
    · rw [ite_eq_right hi,ite_eq_right (by omega : ¬i < m)]
  have hpb : prefixPolynomial n B=prefixPolynomial m b := by
    ext i
    rw [prefixPolynomial_coeff,prefixPolynomial_coeff]
    by_cases hi : i < n
    · rw [ite_eq_left hi,hB i hi]
    · rw [ite_eq_right hi,ite_eq_right (by omega : ¬i < m)]
  have hd : ((prefixPolynomial m a)*(prefixPolynomial m b)).degree < (n:WithBot ℕ) :=
    (Polynomial.degree_lt_iff_coeff_zero _ n).mpr
      (fun i hi=>prefix_product_high_zero m a b i (by omega))
  rw [←prefixPolynomial_eval,←prefixPolynomial_eval,hpa,hpb,
    ←Polynomial.eval_mul,←prefixPolynomial_eval,prefixPolynomial_recover n _ hd]

theorem recover_ordinary_product (ell m : ℕ) (hm : 2*m ≤ 2^(ell+1))
    (w u : R) (hw : w^(2^ell)= -1) (hu : u*((2^(ell+1):ℕ):R)=1)
    (a b A B : ℕ → R)
    (hA : ∀i,i < 2^(ell+1) → A i=if i < m then a i else 0)
    (hB : ∀i,i < 2^(ell+1) → B i=if i < m then b i else 0)
    (t : ℕ) (ht : t < 2^(ell+1)) :
    u*transform (2^(ell+1)) w
      (fun j=>transform (2^(ell+1)) w A j*transform (2^(ell+1)) w B j)
      (reversedIndex (2^(ell+1)) t)=
      ((prefixPolynomial m a)*(prefixPolynomial m b)).coeff t := by
  have h : (fun j=>transform (2^(ell+1)) w A j*transform (2^(ell+1)) w B j)=
      transform (2^(ell+1)) w ((prefixPolynomial m a)*(prefixPolynomial m b)).coeff := by
    funext j
    exact transformed_product m (2^(ell+1)) hm w a b A B hA hB j
  rw [h]
  exact scaled_forward_twice ell w u hw hu _ t ht

end NLAQuotientFFTConvolution
