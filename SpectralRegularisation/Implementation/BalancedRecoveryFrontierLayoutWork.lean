module

public import SpectralRegularisation.Implementation.PolynomialFullGcdFrontierExecutionWork
public import SpectralRegularisation.Implementation.BalancedRecoveryCircleSpanWork
public import SpectralRegularisation.Implementation.BalancedRecoveryClusterPairWork

@[expose] public section

/-! Ghost upper layouts for the existing factor-recovery code. No layout is
a machine input. The genuine GCD allocation bound supplies inverseEnd; the
other layouts are the unchanged executed clients' exact return formulas.
All dependence on the input arena is additive with coefficient one. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryFrontierLayout

def inverseEnd (radix m B : ℕ) : ℕ :=
  NLAPolynomialFullGcdFrontierExecution.monicFront (2*m+1)
    (NLADyadicRecoveryPowerProgram.workspaceEnd radix m B)

def compactEnd (radix m B : ℕ) : ℕ :=
  NLABalancedRecoveryInverseCropProgram.workspaceEnd radix m (4*m+2) (inverseEnd radix m B)

def rowEnd (radix m B : ℕ) : ℕ :=
  NLABrentKungRawLaurentRowProgram.workspaceEnd radix m (compactEnd radix m B)

def afterInverseCircle (radix m k A : ℕ) : ℕ :=
  NLARootCirclePreparationProgram.workspaceEnd radix k
    (NLABalancedRecoveryExpReverseProgram.workspaceEnd radix k
      (NLABrentKungRawLaurentRowProgram.workspaceEnd radix m
        (NLABalancedRecoveryInverseCropProgram.workspaceEnd radix m (4*m+2) A)))

def circleEnd (radix m k B : ℕ) : ℕ :=
  afterInverseCircle radix m k (inverseEnd radix m B)

def rawCircleEnd (radix m k B : ℕ) : ℕ :=
  NLABalancedRecoveryQuotientProgram.workspaceEnd radix m k
    (circleEnd radix m k (NLARootCirclePreparationProgram.workspaceEnd radix m B))

def clusterEnd (radix m k B : ℕ) : ℕ :=
  NLABalancedRecoveryQuotientProgram.workspaceEnd radix m k
    (NLARootCirclePreparationProgram.workspaceEnd radix k (B+2*(k+1)))

def factorEnd (radix m k B : ℕ) : ℕ := max (rawCircleEnd radix m k B) (clusterEnd radix m k B)+2*(m+1)

theorem crop_mono (radix m N A B : ℕ) (h : A≤B) :
    NLABalancedRecoveryInverseCropProgram.workspaceEnd radix m N A≤
      NLABalancedRecoveryInverseCropProgram.workspaceEnd radix m N B := by
  unfold NLABalancedRecoveryInverseCropProgram.workspaceEnd
    NLABalancedRecoveryInverseCropProgram.compactBase NLABalancedRecoveryInverseCropProgram.quotientWork
  omega

theorem raw_row_mono (radix m A B : ℕ) (h : A≤B) :
    NLABrentKungRawLaurentRowProgram.workspaceEnd radix m A≤
      NLABrentKungRawLaurentRowProgram.workspaceEnd radix m B := by
  unfold NLABrentKungRawLaurentRowProgram.workspaceEnd NLABrentKungRawLaurentRowProgram.localWorkspace
    NLABrentKungRawLaurentRowProgram.derivativeBase NLABrentKungLaurentPreparationProgram.workspaceEnd
    NLABrentKungLaurentPreparationProgram.reciprocalBase NLABrentKungLaurentRowProgram.workspaceEnd
    NLABrentKungLaurentRowProgram.productBase NLABrentKungLaurentRowProgram.paddedBase
    NLABrentKungLaurentRowProgram.reversedBase NLABrentKungModularProductProgram.workspaceEnd
    NLABrentKungLaurentRowProgram.modularWorkspace
  omega

theorem exp_mono (radix k A B : ℕ) (h : A≤B) :
    NLABalancedRecoveryExpReverseProgram.workspaceEnd radix k A≤
      NLABalancedRecoveryExpReverseProgram.workspaceEnd radix k B := by
  unfold NLABalancedRecoveryExpReverseProgram.workspaceEnd NLAPolynomialExpLayout.workspaceEnd
  omega

theorem forward_mono (radix k A B : ℕ) (h : A≤B) :
    NLARootCirclePreparationProgram.workspaceEnd radix k A≤
      NLARootCirclePreparationProgram.workspaceEnd radix k B := by
  unfold NLARootCirclePreparationProgram.workspaceEnd
  omega

theorem quotient_mono (radix m k A B : ℕ) (h : A≤B) :
    NLABalancedRecoveryQuotientProgram.workspaceEnd radix m k A≤
      NLABalancedRecoveryQuotientProgram.workspaceEnd radix m k B := by
  unfold NLABalancedRecoveryQuotientProgram.workspaceEnd NLABalancedRecoveryQuotientProgram.workBase
  omega

theorem afterInverseCircle_mono (radix m k A B : ℕ) (h : A≤B) :
    afterInverseCircle radix m k A≤afterInverseCircle radix m k B := by
  exact forward_mono _ _ _ _ (exp_mono _ _ _ _ (raw_row_mono _ _ _ _ (crop_mono _ _ _ _ _ h)))

theorem rawCircleEnd_affine (radix m k B : ℕ) : rawCircleEnd radix m k B=B+rawCircleEnd radix m k 0 := by
  unfold rawCircleEnd circleEnd afterInverseCircle inverseEnd
    NLAPolynomialFullGcdFrontierExecution.monicFront NLAPolynomialFullGcdFrontierExecution.outerFront
    NLAPolynomialFullGcdFrontierGenericRound.roundSpace NLADyadicRecoveryPowerProgram.workspaceEnd
    NLABalancedRecoveryQuotientProgram.workspaceEnd NLABalancedRecoveryQuotientProgram.workBase
    NLARootCirclePreparationProgram.workspaceEnd NLABalancedRecoveryExpReverseProgram.workspaceEnd
    NLAPolynomialExpLayout.workspaceEnd NLABalancedRecoveryInverseCropProgram.workspaceEnd
    NLABalancedRecoveryInverseCropProgram.compactBase NLABalancedRecoveryInverseCropProgram.quotientWork
    NLABrentKungRawLaurentRowProgram.workspaceEnd NLABrentKungRawLaurentRowProgram.localWorkspace
    NLABrentKungRawLaurentRowProgram.derivativeBase NLABrentKungLaurentPreparationProgram.workspaceEnd
    NLABrentKungLaurentPreparationProgram.reciprocalBase NLABrentKungLaurentRowProgram.workspaceEnd
    NLABrentKungLaurentRowProgram.productBase NLABrentKungLaurentRowProgram.paddedBase
    NLABrentKungLaurentRowProgram.reversedBase NLABrentKungModularProductProgram.workspaceEnd
    NLABrentKungLaurentRowProgram.modularWorkspace
  ring

theorem clusterEnd_affine (radix m k B : ℕ) : clusterEnd radix m k B=B+clusterEnd radix m k 0 := by
  unfold clusterEnd NLABalancedRecoveryQuotientProgram.workspaceEnd NLABalancedRecoveryQuotientProgram.workBase
    NLARootCirclePreparationProgram.workspaceEnd
  ring

theorem factorEnd_affine (radix m k B : ℕ) : factorEnd radix m k B=B+factorEnd radix m k 0 := by
  unfold factorEnd
  rw [rawCircleEnd_affine radix m k B,clusterEnd_affine radix m k B]
  omega

end NLABalancedRecoveryFrontierLayout
end
