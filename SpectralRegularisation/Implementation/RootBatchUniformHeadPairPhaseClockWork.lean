module

public import SpectralRegularisation.Implementation.RootBatchCofactorManuscriptClockWork
public import SpectralRegularisation.Implementation.RootBatchHeadExponentWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
namespace NLARootBatch.ExactHead
open NLARootBatch.Pairing NLARootPhaseParameters NLAFFTClientCauchyDenseTailData
  NLAFFTClientBatchedCoreArbitraryLogScale

def headPairClock (q k n r l d hr hl ptr : ℕ) : ℕ :=
  pairedCofactorClock n r l ptr+wholeClock 32 q k n r d hr+wholeClock 32 q k n l d hl+
    operandBill n r d 0+operandBill n l d 0

/-- One scheme and one universal constant precede all dimensions, depths,
ranks, addresses and observed high-row counts in the physical head call. -/
theorem uniform_all_node_head_pair_clock : ∃ q k : ℕ,∃ sch:NLAFixedRankMatrix.Scheme q k,
    ∃ C:ℝ,2≤q ∧ 0<C ∧ ∀ n L τ r l d hr hl ptr : ℕ,
      1≤n → 1≤L → r≤phaseK n+1 → l≤phaseK n+1 →
      d*τ≤322*n*L → (n:ℝ)^(23/192:ℝ)≤(τ:ℝ) →
      (pairedCofactorClock n r l ptr+wholeClock 32 q k n r d hr+wholeClock 32 q k n l d hl+
        operandBill n r d L+operandBill n l d L:ℕ)≤
        C*logSix n*(L:ℝ)*(n:ℝ)^(1+545/576:ℝ) := by
  obtain ⟨q,k,sch,C,hq,Cpos,headBound⟩:=uniform_two_head_cutoff_clock
  let C0:ℝ:=23328*(pairedClockConstant:ℝ)+2600*C+9038
  refine ⟨q,k,sch,C0,hq,by dsimp [C0];positivity,?_⟩
  intro n L τ r l d hr hl ptr n1 L1 rK lK precision tauLower
  have npos:0<n:=by omega
  have nbase:1≤(n:ℝ):=by exact_mod_cast n1
  have Lbase:1≤(L:ℝ):=by exact_mod_cast L1
  have τpos:0<τ:=by
    have positive:(0:ℝ)<τ:=(Real.rpow_pos_of_pos (by positivity : (0:ℝ)<n) _).trans_le tauLower
    exact_mod_cast positive
  have rankCap:phaseK n+1≤16*n:=by have:=phaseK_upper n n1;omega
  have heads:=headBound n L τ (phaseK n) r l d hr hl npos τpos rankCap rK lK precision
  have headPower:=mul_le_mul_of_nonneg_left (manuscript_head_rate n L τ n1 L1 tauLower)
    (show 0≤2*C by positivity)
  have pairs:=paired_cofactor_manuscript_clock n r l ptr n1 rK lK
  have logarithm:0≤logSix n:=le_trans (by norm_num) (logSix_ge_one n)
  have nPower:(n:ℝ)≤(n:ℝ)^(1+545/576:ℝ):=by
    have h:=Real.rpow_le_rpow_of_exponent_le nbase (show (1:ℝ)≤1+545/576 by norm_num)
    simpa only [Real.rpow_one] using h
  have rowBudget:(n:ℝ)*L≤logSix n*(L:ℝ)*(n:ℝ)^(1+545/576:ℝ):=by
    calc
      _ ≤ (n:ℝ)^(1+545/576:ℝ)*L:=mul_le_mul_of_nonneg_right nPower (by positivity)
      _ ≤ logSix n*((n:ℝ)^(1+545/576:ℝ)*L):=by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (logSix_ge_one n)
          (show 0≤(n:ℝ)^(1+545/576:ℝ)*L by positivity)
      _ = _:=by ring
  have pairedBudget:23328*(pairedClockConstant:ℝ)*logSix n*(n:ℝ)^(1+545/576:ℝ)≤
      23328*(pairedClockConstant:ℝ)*logSix n*(L:ℝ)*(n:ℝ)^(1+545/576:ℝ):=by
    have h:=mul_le_mul_of_nonneg_left Lbase
      (show 0≤23328*(pairedClockConstant:ℝ)*logSix n*(n:ℝ)^(1+545/576:ℝ) by positivity)
    nlinarith only [h]
  push_cast at heads ⊢
  dsimp only [C0]
  nlinarith only [heads,headPower,pairs,rowBudget,pairedBudget]
#print axioms uniform_all_node_head_pair_clock
end NLARootBatch.ExactHead
end
