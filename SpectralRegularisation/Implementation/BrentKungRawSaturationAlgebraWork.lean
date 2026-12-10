module

public import SpectralRegularisation.Implementation.BrentKungRawPowerRateExecutionWork
public import SpectralRegularisation.Implementation.BrentKungModularInverseWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawSaturationAlgebra
open Polynomial NLABrentKungRawPowerGeometry NLABrentKungSaturation NLABrentKungModularInverse

def computedDivisor (W v : Polynomial ℂ) : Polynomial ℂ :=
  gcd (normalizedModulus W) (v^(W.natDegree+1)%normalizedModulus W)

def computedModulus (W v : Polynomial ℂ) : Polynomial ℂ :=
  normalizedModulus W / computedDivisor W v

theorem computedDivisor_eq (W v : Polynomial ℂ) (hW : W≠0) :
    computedDivisor W v=saturationDivisor (normalizedModulus W) v := by
  rw [saturationDivisor_eq_gcd_mod,normalizedModulus_natDegree W hW]
  rfl

theorem computedModulus_eq (W v : Polynomial ℂ) (hW : W≠0) :
    computedModulus W v=saturatedModulus (normalizedModulus W) v := by
  rw [computedModulus,computedDivisor_eq W v hW]
  rfl

theorem computedDivisor_monic (W v : Polynomial ℂ) (hW : W≠0) :
    (computedDivisor W v).Monic := by
  rw [computedDivisor_eq W v hW]
  exact saturationDivisor_monic _ _ (normalizedModulus_monic W hW).ne_zero

theorem computedModulus_monic (W v : Polynomial ℂ) (hW : W≠0) :
    (computedModulus W v).Monic := by
  rw [computedModulus_eq W v hW]
  exact saturatedModulus_monic _ _ (normalizedModulus_monic W hW)

theorem computedModulus_coprime (W v : Polynomial ℂ) (hW : W≠0) :
    IsCoprime (computedModulus W v) v := by
  rw [computedModulus_eq W v hW]
  exact saturated_isCoprime _ _ (normalizedModulus_monic W hW).ne_zero

theorem computed_factorization (W v : Polynomial ℂ) (hW : W≠0) :
    computedDivisor W v*computedModulus W v=normalizedModulus W := by
  rw [computedDivisor_eq W v hW,computedModulus_eq W v hW]
  exact divisor_mul_modulus _ _ (normalizedModulus_monic W hW).ne_zero

theorem computed_degrees (W v : Polynomial ℂ) (hW : W≠0) :
    (computedDivisor W v).natDegree+(computedModulus W v).natDegree=W.natDegree := by
  have h:=natDegree_mul (computedDivisor_monic W v hW).ne_zero (computedModulus_monic W v hW).ne_zero
  rw [computed_factorization W v hW,normalizedModulus_natDegree W hW] at h
  exact h.symm

end NLABrentKungRawSaturationAlgebra
end
