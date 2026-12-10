module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorLayoutDataWork

@[expose] public section

/-! Exact arena extents and all extra strided-gather gaps. These are
kernel-checked Nat polynomial inequalities, including all zero ranks. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorLayout
open DeterministicSpectralRegularisation NLALocalIterationLowNumeratorFactorization

theorem workspaceEnd_eq (d r F : ℕ) :
    workspaceEnd d r F=F+10*(d*r)+8*(r*r)+16*d+15*r+16 := by
  unfold workspaceEnd finalBasis finalAdjBuffer compactNorms compactCoefficients compactBasisStar
    coefficientPlain squareAdjBuffer coefficientTempStar normalizedStar normalized residual sumVector
    basisPlain transposeBuffer projection input norms coefficientStar basisStar reserve
  ring

theorem workspaceEnd_le (initial : MachineState) :
    workspaceEnd (initial.indices 0) (initial.indices 1) (initial.indices 31) <= factorEnd initial := by
  rw [workspaceEnd_eq]
  unfold factorEnd
  omega

theorem outputEnd_le_reserve (d r F q : ℕ) (hq : q <= r) :
    outputEnd d r F q <= reserve d r F := by
  have hd:=Nat.mul_le_mul_left d hq
  have hr:=Nat.mul_le_mul_right r hq
  unfold outputEnd reserve
  omega

theorem source_gather_gap (d r F A j : ℕ) (hj : j < r) (hs : A+2*(d*r) <= F) :
    A+2*j+d*(2*r) <= input d r F := by
  unfold input norms coefficientStar basisStar reserve
  ring_nf at hs ⊢
  omega

theorem basis_adjoint_gaps (d r F : ℕ) :
    basisStar d r F+2*(r*d)+2*d <= transposeBuffer d r F ∧
    transposeBuffer d r F+2*r <= basisPlain d r F := by
  constructor
  · unfold transposeBuffer projection input norms coefficientStar basisStar reserve
    ring_nf
    omega
  · exact Nat.le_refl _

theorem coefficient_adjoint_gaps (d r F : ℕ) :
    coefficientStar d r F+2*(r*r)+2*r <= squareAdjBuffer d r F ∧
    squareAdjBuffer d r F+2*r <= coefficientPlain d r F := by
  constructor
  · unfold squareAdjBuffer coefficientTempStar normalizedStar normalized residual sumVector basisPlain
      transposeBuffer projection input norms coefficientStar basisStar reserve
    ring_nf
    omega
  · exact Nat.le_refl _

theorem final_adjoint_gaps (d r F q : ℕ) (hq : q <= r) :
    compactBasisStar d r F+2*(q*d)+2*d <= finalAdjBuffer d r F ∧
    finalAdjBuffer d r F+2*q <= finalBasis d r F := by
  have hd:=Nat.mul_le_mul_right d hq
  constructor
  · unfold finalAdjBuffer compactNorms compactCoefficients compactBasisStar
    ring_nf at hd ⊢
    omega
  · unfold finalBasis
    omega

theorem projection_norm_gap (d r F : ℕ) :
    norms d r F+r <= projection d r F := by
  unfold projection input
  omega

end NLALocalIterationLowNumeratorLayout
end
