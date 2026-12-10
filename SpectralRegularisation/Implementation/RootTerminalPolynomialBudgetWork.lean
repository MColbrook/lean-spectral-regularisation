module

public import SpectralRegularisation.Implementation.RootTerminalStaticPriceWork
public import SpectralRegularisation.Implementation.RootTerminalUniformRootChargeWork
public import SpectralRegularisation.Implementation.RootTerminalPolynomialFrontWork
public import SpectralRegularisation.Implementation.RootIndividualVariableRootPriceWork
public import SpectralRegularisation.Implementation.RootTerminalFastLoopWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalClock
open NLARootLocalStagePotential NLARootTerminalContinuation NLARootIndividualReference
  NLARootGeneralGenerator NLAExternalUniformMatrixBackend NLARootTerminalCompact

def totalRoundCoefficient (q R : ℕ) (be : UniformBackend) (C : ℝ) : ℝ :=
  abs (fixedCoefficient q R C)+abs (fastPhaseCoefficient be)+abs (uniformRootCoefficient (terminalFrontConstant q R))+3100000

def polynomialBudget (q R : ℕ) (be : UniformBackend) (C : ℝ) (n L : ℕ) : ℕ :=
  ⌈totalRoundCoefficient q R be C⌉₊*(n+1)^2*L^11

theorem raise_price (c n L : ℝ) (hL : 1≤L) (k : ℕ) (hk : k≤11) :
    c*n^2*L^k≤abs c*n^2*L^11:=by
  have start:=mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg n)
  have mult:=mul_le_mul_of_nonneg_right start (pow_nonneg (show 0≤L by linarith) k)
  exact mult.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hk) (mul_nonneg (abs_nonneg _) (sq_nonneg n)))

theorem polynomial_round_budget (q R : ℕ) (be : UniformBackend) (C : ℝ) (p : Parameters) :
    FastRoundBudget q R be C p (polynomialBudget q R be C p.n p.L) := by
  intro f cap
  let F:=terminalFrontConstant q R
  let front:=advanceFront q R p.n f
  have lp : (1:ℝ)≤p.L:=by exact_mod_cast p.level_positive
  have fc : front≤F*(p.n+1)^2*p.L^8:=terminal_advance_front q R p.n p.L f p.level_positive cap
  have root:=uniform_root_charge p F front fc
  have base := (phase_free_clock q R C p).1
  have bump (c : ℝ) (k : ℕ) (hk : k≤11):=
    raise_price c ((p.n:ℝ)+1) (p.L:ℝ) lp k hk
  have fPaid:=base.trans (bump _ 6 (by decide))
  have pPaid:=bump (fastPhaseCoefficient be) 4 (by decide)
  have rootPaid:=root.trans (bump _ 11 le_rfl)
  have natExtra:=terminal_extra_round p.n p.L p.level_positive
  have extra : (extraRoundCost p.n p.L:ℝ)≤3100000*((p.n:ℝ)+1)^2*(p.L:ℝ)^1:=by
    simpa only [pow_one] using (show (extraRoundCost p.n p.L:ℝ)≤3100000*((p.n:ℝ)+1)^2*(p.L:ℝ) by exact_mod_cast natExtra)
  have exPaid:=extra.trans (bump _ 1 (by decide))
  norm_num only [abs_of_nonneg (show (0:ℝ)≤3100000 by norm_num)] at exPaid
  have total : fastAdvanceFixed q R C p+fastPhaseCoefficient be*((p.n:ℝ)+1)^2*(p.L:ℝ)^4+
      rootCharge p.n p.L front+(extraRoundCost p.n p.L:ℝ)≤totalRoundCoefficient q R be C*((p.n:ℝ)+1)^2*(p.L:ℝ)^11 := by
    unfold totalRoundCoefficient
    dsimp only [F] at rootPaid
    nlinarith only [fPaid,pPaid,rootPaid,exPaid]
  apply total.trans
  unfold polynomialBudget
  push_cast
  gcongr
  exact Nat.le_ceil _

#print axioms polynomial_round_budget
end NLARootTerminalClock
end
