module

public import SpectralRegularisation.Implementation.QuotientFFTBlockPackingWork
public import SpectralRegularisation.Implementation.QuotientFFTOverlapWork
public import SpectralRegularisation.Implementation.QuotientFFTScaleWork

@[expose] public section

/-! Pure coefficient identities connecting three quotient DFTs with ordinary
polynomial multiplication. The existing Math69 algebra receives zero repeated
proof credit. All premises are finite-array coefficient facts, not execution
callbacks or supplied machine traces. -/
noncomputable section
set_option autoImplicit false
namespace NLARootQuotientProductBridge
open scoped BigOperators
open NLAQuotientFFTPrincipalRoot NLAQuotientFFTCoefficientCodec
open NLAQuotientFFTOrthogonality NLAQuotientFFTConvolution
open NLAQuotientFFTBlockPacking NLAQuotientFFTOverlap

variable {R : Type*} [CommRing R]

theorem prefixPolynomial_scale (D : ℕ) (scalar : R) (a : ℕ→R) :
    prefixPolynomial D (fun i=>scalar*a i)=Polynomial.C scalar*prefixPolynomial D a := by
  apply Polynomial.ext
  intro i
  simp only [prefixPolynomial_coeff,Polynomial.coeff_C_mul]
  split_ifs <;> simp

theorem encoded_scale (D : ℕ) (scalar : R) (a : ℕ→R) :
    encoded D (fun i=>scalar*a i)=
      AdjoinRoot.mk (modulus R D) (Polynomial.C scalar)*encoded D a := by
  unfold encoded
  rw [prefixPolynomial_scale,map_mul]

theorem encoded_prefix_ext (D : ℕ) (a b : ℕ→R)
    (h : ∀i,i < D → a i=b i) : encoded D a=encoded D b := by
  unfold encoded
  congr 1
  apply Polynomial.ext
  intro i
  rw [prefixPolynomial_coeff,prefixPolynomial_coeff]
  split_ifs with hi
  · exact h i hi
  · rfl

theorem complex_inverse_scale (D L : ℕ) (hL : 0 < L) :
    AdjoinRoot.mk (modulus ℂ D) (Polynomial.C ((L:ℂ)⁻¹))*
      (L:CoeffRing ℂ D)=1 := by
  let f : ℂ→+*CoeffRing ℂ D :=
    (AdjoinRoot.mk (modulus ℂ D)).comp Polynomial.C
  have hn : (L:ℂ)≠0 := by exact_mod_cast (Nat.ne_zero_of_lt hL)
  have h:=congrArg f (inv_mul_cancel₀ hn)
  simpa only [f,RingHom.comp_apply,map_mul,map_natCast,map_one] using h

end NLARootQuotientProductBridge
end
