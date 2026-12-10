module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsDataWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsControlWork

@[expose] public section

/-! Exact natural-number layout and quadratic clock. No address or cost
certificate is supplied by a caller. Zero dimensions remain included. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsGeometry
open NLALocalIterationCandidateStatisticsProgram NLALocalIterationCandidateStatisticsData

theorem row_before (n base frontier j : ℕ) (hj : j<n)
    (hSpan : base+2*(n*n) ≤ frontier) : base+2*n*j+2*n ≤ frontier := by
  have h:=Nat.mul_le_mul_left (2*n) (Nat.succ_le_of_lt hj)
  nlinarith only [h,hSpan]

theorem table_entry_before (n base j : ℕ) (hj : j<n) : base+2*j+2 ≤ base+2*n := by omega

theorem layout (n B : ℕ) :
    B ≤ transposeBase n B ∧ transposeBase n B+2*(n*n)=alphaBase n B ∧
    alphaBase n B+2*n=betaBase n B ∧ betaBase n B+2*n=pairingBase n B ∧
    pairingBase n B+2*n=finalEnd n B ∧ finalEnd n B=B+2*(n*n)+8*n := by
  unfold finalEnd pairingBase betaBase alphaBase transposeBase
  constructor
  · omega
  · refine ⟨rfl,rfl,rfl,rfl,?_⟩
    ring

theorem array_order (n B : ℕ) : B ≤ transposeBase n B ∧
    transposeBase n B ≤ alphaBase n B ∧ alphaBase n B ≤ betaBase n B ∧
    betaBase n B ≤ pairingBase n B ∧ pairingBase n B ≤ finalEnd n B := by
  unfold finalEnd pairingBase betaBase alphaBase transposeBase
  omega

theorem row_output_order (n B j : ℕ) (hj : j<n) :
    alphaBase n B+2*j+2 ≤ betaBase n B+2*j ∧
    betaBase n B+2*j+2 ≤ pairingBase n B+2*j ∧
    pairingBase n B+2*j+2 ≤ finalEnd n B := by
  unfold finalEnd pairingBase betaBase alphaBase transposeBase
  omega

theorem source_before_alpha (n Y B : ℕ) (hY : Y+2*(n*n) ≤ B) :
    transposeBase n B+2*(n*n) ≤ alphaBase n B ∧ Y+2*(n*n) ≤ alphaBase n B := by
  unfold alphaBase transposeBase
  constructor <;> omega

theorem clock_formula (n : ℕ) : clock n=49*n*n+130*n+84 := by
  rw [clock,bodyClock_formula]
  unfold NLAOrdinaryRectangularTransposeProgram.transposeClock
  ring

theorem clock_quadratic (n : ℕ) : clock n ≤ 1000*(n+1)^2 := by
  rw [clock_formula]
  nlinarith

end NLALocalIterationCandidateStatisticsGeometry
end
