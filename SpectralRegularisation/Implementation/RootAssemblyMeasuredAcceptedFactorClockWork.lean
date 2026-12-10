module

public import SpectralRegularisation.Implementation.RootBatchPencilPackFactorsWork
public import SpectralRegularisation.Implementation.RootBatchPencilArenaAllocationWork

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootBatch.Log NLARootBatch.Log.Pack
theorem accepted_factor_clock (n k B front:ℕ)(room:recordBase n B (k+1)≤front) {prep:ℕ}
    (bill:prep≤18+1+(factorsClock (arenaOf n (k+1) B front room)+11)+3):
    prep≤1200*((k+2)^2+n*(k+2)):=by
  dsimp only [factorsClock,arenaOf,NLAOrdinaryRectangularTransposeProgram.transposeClock] at bill
  ring_nf at bill ⊢
  omega

theorem accepted_factor_clock_at_rank (n k B front:ℕ)(room:recordBase n B (k+1)≤front)
    (bound:k+1≤n) {prep:ℕ} (bill:prep≤18+1+(factorsClock (arenaOf n (k+1) B front room)+11)+3):
    prep≤2400*(n+1)*(k+2):=by
  have cap:=accepted_factor_clock n k B front room bill
  have k2:k+2≤n+1:=by omega
  have sq:(k+2)^2≤(n+1)*(k+2):=by simpa only [pow_two] using Nat.mul_le_mul_right (k+2) k2
  have nk:n*(k+2)≤(n+1)*(k+2):=Nat.mul_le_mul_right _ (Nat.le_succ n)
  calc prep ≤ 1200*((n+1)*(k+2)+(n+1)*(k+2)):=cap.trans (Nat.mul_le_mul_left _ (Nat.add_le_add sq nk))
       _ = _:=by ring
end NLARootBatch.LocalTarget
end
