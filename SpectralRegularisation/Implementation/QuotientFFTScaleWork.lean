module

public import SpectralRegularisation.Implementation.QuotientFFTConvolutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTScale
open NLAQuotientFFTPrincipalRoot
variable {R : Type*} [CommRing R]

theorem dyadic_scale (ell : ℕ) (half : R) (hh : half*(2:R)=1) :
    half^ell*((2^ell:ℕ):R)=1 := by
  rw [Nat.cast_pow,Nat.cast_ofNat,←mul_pow,hh,one_pow]

def quotientHalf (D : ℕ) : CoeffRing ℂ D := AdjoinRoot.of (modulus ℂ D) (1/2:ℂ)

def quotientScale (D ell : ℕ) : CoeffRing ℂ D := (quotientHalf D)^ell

theorem quotientHalf_two (D : ℕ) : quotientHalf D*(2:CoeffRing ℂ D)=1 := by
  have h : (1/2:ℂ)*2=1:=by norm_num
  have hm:=congrArg (AdjoinRoot.of (modulus ℂ D)) h
  simpa only [map_mul,map_ofNat,map_one,quotientHalf] using hm

theorem quotientScale_correct (D ell : ℕ) :
    quotientScale D ell*((2^ell:ℕ):CoeffRing ℂ D)=1 :=
  dyadic_scale ell (quotientHalf D) (quotientHalf_two D)

/-- A root is a formal monomial with exponent 2 or 4. -/
def rootStep (h : ℕ) : ℕ := 2^((h+1)/2-h/2+1)

theorem rootStep_capacity (h : ℕ) : rootStep h*(2^(h/2))=2^((h+1)/2+1) := by
  unfold rootStep
  rw [←pow_add]
  congr 1
  omega

theorem capacity_half_root (h : ℕ) :
    ((quotientRoot ℂ (2^((h+1)/2+1)))^(rootStep h))^(2^(h/2))= -1 :=
  quotient_half_root _ _ _ (rootStep_capacity h)

end NLAQuotientFFTScale
