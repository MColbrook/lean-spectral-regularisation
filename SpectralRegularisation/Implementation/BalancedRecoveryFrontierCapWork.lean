module

public import SpectralRegularisation.Implementation.BalancedRecoveryFrontierLayoutWork
public import SpectralRegularisation.Implementation.BalancedRecoveryClockGeometryWork

@[expose] public section

/-! Pure caps for the retained additive workspace formulas. No execution,
trace, allocation correctness or live-output/scratch identification is asserted. -/
set_option autoImplicit false
namespace NLABalancedRecoveryFrontierCap
open NLABalancedRecoveryFrontierLayout

theorem rawCircleEnd_bound (m k B : ℕ) (hk : k≤m) :
    rawCircleEnd 4 m k B≤B+400000*(2*m+1)*(2*m+2)^2+8386*m+5028 := by
  have hP : 2^Nat.clog 2 (m+1)≤2*(m+1) := by
    simpa only [max_eq_right (by omega : 1≤m+1)] using
      (NLABalancedRecoveryClockGeometry.ceil_capacity_bound (m+1)).2
  have hE : 2^Nat.clog 2 (k+1)≤2*(k+1) := by
    simpa only [max_eq_right (by omega : 1≤k+1)] using
      (NLABalancedRecoveryClockGeometry.ceil_capacity_bound (k+1)).2
  have hQ : 2^Nat.clog 2 (max (m+1) ((4*m+2)-m))≤6*m+4 := by
    have h:= (NLABalancedRecoveryClockGeometry.ceil_capacity_bound (max (m+1) ((4*m+2)-m))).2
    have hm : max 1 (max (m+1) ((4*m+2)-m))≤3*m+2 := by omega
    omega
  have hR : 2^Nat.clog 2 (max (k+1) ((m+1)-k))≤2*(m+1) := by
    have h:= (NLABalancedRecoveryClockGeometry.ceil_capacity_bound (max (k+1) ((m+1)-k))).2
    have hm : max 1 (max (k+1) ((m+1)-k))≤m+1 := by omega
    omega
  simp only [rawCircleEnd,circleEnd,afterInverseCircle,inverseEnd,
    NLAPolynomialFullGcdFrontierExecution.monicFront,NLAPolynomialFullGcdFrontierExecution.outerFront,
    NLAPolynomialFullGcdFrontierGenericRound.roundSpace,NLADyadicRecoveryPowerProgram.workspaceEnd,
    NLABalancedRecoveryInverseCropProgram.workspaceEnd,NLABalancedRecoveryInverseCropProgram.compactBase,
    NLABalancedRecoveryInverseCropProgram.quotientWork,NLABalancedRecoveryInverseCropProgram.capacity,
    NLABrentKungRawLaurentRowProgram.workspaceEnd,NLABrentKungRawLaurentRowProgram.localWorkspace,
    NLABrentKungRawLaurentRowProgram.derivativeBase,NLABrentKungLaurentPreparationProgram.workspaceEnd,
    NLABrentKungLaurentPreparationProgram.reciprocalBase,NLABrentKungLaurentPreparationProgram.capacity,
    NLABrentKungLaurentRowProgram.workspaceEnd,NLABrentKungLaurentRowProgram.productBase,
    NLABrentKungLaurentRowProgram.paddedBase,NLABrentKungLaurentRowProgram.reversedBase,
    NLABrentKungLaurentRowProgram.modularWorkspace,NLABrentKungModularProductProgram.workspaceEnd,
    NLAToomRootExecution.scratchWords,NLABalancedRecoveryExpReverseProgram.workspaceEnd,
    NLAPolynomialExpLayout.workspaceEnd,NLARootCirclePreparationProgram.workspaceEnd,
    NLABalancedRecoveryQuotientProgram.workspaceEnd,NLABalancedRecoveryQuotientProgram.workBase,
    NLABalancedRecoveryQuotientProgram.capacity,NLATruncatedReciprocalMachine.workCapacity,max_self]
  nlinarith [hP,hE,hQ,hR]

theorem clusterEnd_bound (m k B : ℕ) (hk : k≤m) :
    clusterEnd 4 m k B≤B+840*(m+1) := by
  have hR : 2^Nat.clog 2 (max (k+1) ((m+1)-k))≤2*(m+1) := by
    have h:= (NLABalancedRecoveryClockGeometry.ceil_capacity_bound (max (k+1) ((m+1)-k))).2
    have hm : max 1 (max (k+1) ((m+1)-k))≤m+1 := by omega
    omega
  simp only [clusterEnd,NLABalancedRecoveryQuotientProgram.workspaceEnd,
    NLABalancedRecoveryQuotientProgram.workBase,NLABalancedRecoveryQuotientProgram.capacity,
    NLATruncatedReciprocalMachine.workCapacity,NLARootCirclePreparationProgram.workspaceEnd]
  nlinarith [hR]

theorem factorEnd_bound (m k B : ℕ) (hk : k≤m) :
    factorEnd 4 m k B≤B+4000000*(m+1)^3 := by
  have hCircle:=rawCircleEnd_bound m k B hk
  have hCluster:=clusterEnd_bound m k B hk
  have hMax : max (rawCircleEnd 4 m k B) (clusterEnd 4 m k B)≤
      B+400000*(2*m+1)*(2*m+2)^2+8386*m+5028 := by
    apply max_le hCircle
    nlinarith [Nat.zero_le ((2*m+1)*(2*m+2)^2)]
  unfold factorEnd
  nlinarith [hMax,Nat.zero_le (m*m),Nat.zero_le (m*m*m)]

end NLABalancedRecoveryFrontierCap
