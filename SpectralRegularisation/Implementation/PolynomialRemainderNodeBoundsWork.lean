module

/- A derived linear workspace bound for repeated actual remainder calls. -/
public import SpectralRegularisation.Implementation.PolynomialRemainderNodeWork

@[expose] public section

noncomputable section
namespace NLAPolynomialRemainderNodeBounds
open NLAPolynomialRemainderNodeCalls

theorem workCapacity_upper (N d : ℕ) : workCapacity N d < 2*max 1 (max (d+1) (N-d)) := by
  simpa only [workCapacity,NLATruncatedReciprocalMachine.workCapacity,
    NLAFixedArityToom.paddedCount,NLAFixedArityToom.paddingLevel] using
    NLAFixedArityToom.paddedCount_lt_radix_mul 2 (max (d+1) (N-d)) (by decide)

theorem workspaceEnd_le (k N W d Uq U : ℕ) (hN : N ≤ U) (hQ : Uq ≤ U) (hDegree : d+1 ≤ Uq) :
    workspaceEnd k N W d ≤ W+(134*k+24)*U := by
  have hM : d+1 ≤ U := hDegree.trans hQ
  have hPositive : 1 ≤ U := by omega
  have hMax : max 1 (max (d+1) (N-d)) ≤ U := by
    exact max_le hPositive (max_le hM ((Nat.sub_le N d).trans hN))
  have hP : workCapacity N d ≤ 2*U := by
    exact (workCapacity_upper N d).le.trans (Nat.mul_le_mul_left 2 hMax)
  have hMul := Nat.mul_le_mul_left (67*k+10) hP
  have hForm : workspaceEnd k N W d = W+2*(d+1)+2*N+(67*k+10)*workCapacity N d := by
    unfold workspaceEnd NLAToomRootExecution.scratchWords
    ring
  rw [hForm]
  calc
    _ ≤ W+2*U+2*U+(67*k+10)*(2*U) := by omega
    _ = W+(134*k+24)*U := by ring

end NLAPolynomialRemainderNodeBounds
