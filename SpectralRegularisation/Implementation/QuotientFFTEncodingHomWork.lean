module

public import SpectralRegularisation.Implementation.QuotientFFTCoefficientCodecWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTEncodingHom
open scoped BigOperators
open NLAQuotientFFTPrincipalRoot NLAQuotientFFTCoefficientCodec
variable {R : Type*} [CommRing R]

theorem encoded_sum (D : ℕ) (a : ℕ → R) : encoded D a=
    ∑i ∈ Finset.range D,AdjoinRoot.of (modulus R D) (a i)*(quotientRoot R D)^i := by
  unfold encoded prefixPolynomial
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_X]
  rfl

theorem encoded_zero (D : ℕ) : encoded D (fun _=>(0:R))=0 := by
  have hp : prefixPolynomial D (fun _=>(0:R))=0 := by
    ext i
    simp [prefixPolynomial_coeff]
  unfold encoded
  rw [hp,map_zero]

theorem encoded_add (D : ℕ) (a b : ℕ → R) :
    encoded D (fun i=>a i+b i)=encoded D a+encoded D b := by
  have hp : prefixPolynomial D (fun i=>a i+b i)=prefixPolynomial D a+prefixPolynomial D b := by
    ext i
    simp only [prefixPolynomial_coeff,Polynomial.coeff_add]
    split_ifs <;> simp
  unfold encoded
  rw [hp,map_add]

theorem encoded_sub (D : ℕ) (a b : ℕ → R) :
    encoded D (fun i=>a i-b i)=encoded D a-encoded D b := by
  unfold encoded
  rw [prefixPolynomial_sub,map_sub]

theorem encoded_scalar (D : ℕ) (c : R) (a : ℕ → R) :
    encoded D (fun i=>c*a i)=AdjoinRoot.of (modulus R D) c*encoded D a := by
  have hp : prefixPolynomial D (fun i=>c*a i)=Polynomial.C c*prefixPolynomial D a := by
    ext i
    simp only [prefixPolynomial_coeff,Polynomial.coeff_C_mul]
    split_ifs <;> simp only [mul_zero]
  unfold encoded
  rw [hp,map_mul]
  rfl

end NLAQuotientFFTEncodingHom
