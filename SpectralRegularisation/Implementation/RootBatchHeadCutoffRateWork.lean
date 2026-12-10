module

public import SpectralRegularisation.Implementation.RootBatchFullHeadOperandTariffWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.ExactHead
open NLAFFTClientCauchyDenseTailData NLAFFTClientBatchedCoreArbitraryLogScale

def headCutoffRate (n L τ K : ℕ) : ℝ :=
  logSix n*(n:ℝ)*(322*(n:ℝ)*L/(τ:ℝ)+(K:ℝ)+1)*
    (1+((K:ℝ)+1)^(19/50:ℝ))

/-- Charge the high rows at their observed precision budget. The product
retains its 19/50 low-rank power and does not acquire a factor d*w. -/
theorem head_rate_cutoff (n L τ K w d : ℕ) (τpos : 0<τ)
    (width : w≤K+1) (precision : d*τ≤322*n*L) :
    headRate n w d≤headCutoffRate n L τ K := by
  have tpos:0<(τ:ℝ):=by exact_mod_cast τpos
  have dcap:(d:ℝ)≤322*(n:ℝ)*L/(τ:ℝ):=by
    apply (le_div_iff₀ tpos).mpr
    exact_mod_cast precision
  have widthMax:max 1 w≤K+1:=max_le (by omega) width
  have maxCap:max (max 1 w) d≤d+K+1:=max_le (by omega) (by omega)
  have maxReal:((max (max 1 w) d:ℕ):ℝ)≤322*(n:ℝ)*L/(τ:ℝ)+(K:ℝ)+1:=by
    have castMax:((max (max 1 w) d:ℕ):ℝ)≤(d:ℝ)+(K:ℝ)+1:=by exact_mod_cast maxCap
    linarith only [castMax,dcap]
  have widthReal:((max 1 w:ℕ):ℝ)≤(K:ℝ)+1:=by exact_mod_cast widthMax
  have power:((max 1 w:ℕ):ℝ)^(19/50:ℝ)≤((K:ℝ)+1)^(19/50:ℝ):=
    Real.rpow_le_rpow (by positivity) widthReal (by norm_num)
  have logarithm:0≤logSix n:=le_trans (by norm_num) (logSix_ge_one n)
  unfold headRate headCutoffRate
  exact mul_le_mul (mul_le_mul_of_nonneg_left maxReal (by positivity))
    (by linarith only [power]) (by positivity) (by positivity)

theorem head_cutoff_horizon (n L τ q d : ℕ) (τpos : 0<τ)
    (precision : d*τ≤322*n*L) :
    (∑ j∈Finset.range q,headRate n (j+1) d)≤(q:ℝ)*headCutoffRate n L τ q := by
  calc
    _ ≤ ∑ _j∈Finset.range q,headCutoffRate n L τ q:=by
      apply Finset.sum_le_sum
      intro j hj
      apply head_rate_cutoff n L τ q (j+1) d τpos _ precision
      have:=Finset.mem_range.mp hj
      omega
    _ = _:=by simp

/-- A single fixed fast matrix scheme controls both physical head calls,
their source gathers and word reorderings, at every rank and heap address. -/
theorem uniform_two_head_cutoff_clock : ∃ q k : ℕ,∃ sch:NLAFixedRankMatrix.Scheme q k,
    ∃ C:ℝ,2≤q ∧ 0<C ∧ ∀ n L τ K r l d hr hl : ℕ,
      0<n → 0<τ → K+1≤16*n → r≤K+1 → l≤K+1 → d*τ≤322*n*L →
      (wholeClock 32 q k n r d hr+wholeClock 32 q k n l d hl+
        operandBill n r d L+operandBill n l d L+14:ℕ)≤
        2*C*headCutoffRate n L τ K+9038*(n:ℝ)*L := by
  obtain ⟨q,k,sch,C,hq,pos,bound⟩:=uniform_full_head_bound
  refine ⟨q,k,sch,C,hq,pos,?_⟩
  intro n L τ K r l d hr hl npos τpos cap rwid lwid precision
  have right:=bound n r d L hr npos (rwid.trans cap)
  have left:=bound n l d L hl npos (lwid.trans cap)
  have rprice:=mul_le_mul_of_nonneg_left (head_rate_cutoff n L τ K r d τpos rwid precision) pos.le
  have lprice:=mul_le_mul_of_nonneg_left (head_rate_cutoff n L τ K l d τpos lwid precision) pos.le
  push_cast at right left ⊢
  linarith only [right,left,rprice,lprice]
#print axioms head_rate_cutoff
#print axioms head_cutoff_horizon
#print axioms uniform_two_head_cutoff_clock
end NLARootBatch.ExactHead
end
