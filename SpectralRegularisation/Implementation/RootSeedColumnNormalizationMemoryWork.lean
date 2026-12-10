module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationFixedWork

@[expose] public section

/-! Arithmetic and exact word frames for the three disjoint per-row writes. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationMemory
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootSeedColumnNormalizationState

theorem row_span (n base j : ℕ) (hj : j < n) :
    base+2*n*j+2*n ≤ base+2*(n*n) := by
  have h:=Nat.mul_le_mul_left (2*n) (show j+1 ≤ n by omega)
  nlinarith

theorem row_word_bound (n base j i : ℕ) (hj : j < n) (hi : i < n) :
    base+2*n*j+2*i+1 < base+2*(n*n) := by
  have h:=row_span n base j hj
  omega

theorem word_eq (base i : ℕ) (a b : ℕ → ℝ)
    (hr : a (base+2*i)=b (base+2*i))
    (hi : a (base+2*i+1)=b (base+2*i+1)) :
    readComplex a base i=readComplex b base i := by
  simp only [readComplex,hr,hi]

theorem factor_memory_frame (s : MachineState) (a : ℕ)
    (h0 : a  ≠  s.indices 103010) (h1 : a  ≠  s.indices 103011) :
    (factorState s).memory a=s.memory a := by
  simp [factorState,h0,h1]

theorem factor_real_value (s : MachineState) (p : ℕ)
    (hp : s.indices 103010=p) (hq : s.indices 103011=p+1) :
    (factorState s).memory p=s.registers 77 := by
  simp [factorState,hp,hq,show p  ≠  p+1 by omega]

theorem factor_imaginary_value (s : MachineState) (p : ℕ)
    (hq : s.indices 103011=p+1) :
    (factorState s).memory (p+1)=0 := by
  simp [factorState,hq]

theorem reciprocal_division (z : ℂ) (a : ℝ) :
    z/(((a⁻¹:ℝ)):ℂ)=(a:ℂ)*z := by
  simp [Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

end NLARootSeedColumnNormalizationMemory
end
