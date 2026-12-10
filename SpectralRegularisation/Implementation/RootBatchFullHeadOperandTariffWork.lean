module

public import SpectralRegularisation.Implementation.RootBatchExactHeadFromReferenceTablesWork
public import SpectralRegularisation.Implementation.RootBatchExactHeadFullClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.ExactHead
open NLAFFTClientCauchyDenseTailData NLAFFTClientBatchedCoreArbitraryLogScale
/-- The source gathers and both physical word reorderings have a linear-in-L term in addition to the structured product. -/
theorem operand_bill_bound (n w d L:ℕ) (hn:0<n):
    (operandBill n w d L+7:ℕ)≤(700:ℝ)*headRate n w d+4519*n*L:=by
  let v:ℕ:=max (max 1 w) d
  have one:(1:ℝ)≤n:=by exact_mod_cast hn
  have vm:(1:ℝ)≤v:=by exact_mod_cast (le_max_left 1 w).trans (le_max_left (max 1 w) d)
  have wm:(w:ℝ)≤v:=by exact_mod_cast (le_max_right 1 w).trans (le_max_left (max 1 w) d)
  have dm:(d:ℝ)≤v:=by exact_mod_cast le_max_right (max 1 w) d
  have vr:(n:ℝ)*v≤headRate n w d:=by
    have lg:=logSix_ge_one n
    have pw:0≤((max 1 w:ℕ):ℝ)^(19/50:ℝ):=by positivity
    calc (n:ℝ)*v=1*n*v*1:=by ring
         _≤logSix n*n*v*(1+((max 1 w:ℕ):ℝ)^(19/50:ℝ)):=by gcongr <;> linarith
  have wle:=mul_le_mul_of_nonneg_left wm (show 0≤(n:ℝ) by positivity)
  have dle:=mul_le_mul_of_nonneg_left dm (show 0≤(n:ℝ) by positivity)
  have nle:=mul_le_mul_of_nonneg_left vm (show 0≤(n:ℝ) by positivity)
  have ww:=mul_le_mul_of_nonneg_right one (show 0≤(w:ℝ) by positivity)
  unfold operandBill
  push_cast
  nlinarith only [vr,wle,dle,nle,ww,one]
theorem uniform_full_head_bound:∃ q k:ℕ,∃ sch:NLAFixedRankMatrix.Scheme q k,∃ C:ℝ,2≤q ∧ 0<C ∧
    ∀ n w d L heap:ℕ,0<n → w≤16*n → (wholeClock 32 q k n w d heap+operandBill n w d L+7:ℕ)≤C*headRate n w d+4519*n*L:=by
  obtain ⟨q,k,sch,C,hq,pos,bound⟩:=uniform_fast_head_clock
  refine ⟨q,k,sch,C+700,hq,by linarith,?_⟩
  intro n w d L heap hn hw
  have X:=bound n w d heap hn hw
  change (wholeClock 32 q k n w d heap:ℝ)≤C*headRate n w d at X
  have B:=operand_bill_bound n w d L hn
  push_cast at B ⊢
  nlinarith only [X,B]
end NLARootBatch.ExactHead
end
