module

public import SpectralRegularisation.Implementation.RootBatchPhysicalHeadSquaresWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ExactHead
open NLAFFTClientCauchyDenseTailData NLAFFTClientBatchedCoreArbitraryLogScale
def headRate (n w d:ℕ):ℝ:=logSix n*(n:ℝ)*((max (max 1 w) d:ℕ):ℝ)*(1+((max 1 w:ℕ):ℝ)^(19/50:ℝ))
theorem row_charge (n w d:ℕ) (hn:0<n):
    (n*(10*d+19)+12:ℕ)≤(41:ℝ)*headRate n w d:=by
  let v:ℕ:=max (max 1 w) d
  have pos:(1:ℝ)≤n:=by exact_mod_cast hn
  have one:(1:ℝ)≤v:=by exact_mod_cast (le_max_left 1 w).trans (le_max_left (max 1 w) d)
  have dt:(d:ℝ)≤v:=by exact_mod_cast le_max_right (max 1 w) d
  have nv:(n:ℝ)≤(n:ℝ)*v:=by nlinarith only [mul_nonneg (show 0≤(n:ℝ) by positivity) (sub_nonneg.mpr one)]
  have nd:(n:ℝ)*d≤(n:ℝ)*v:=mul_le_mul_of_nonneg_left dt (by positivity)
  have r:(n:ℝ)*v≤headRate n w d:=by
    have l:=logSix_ge_one n
    have z:0≤((max 1 w:ℕ):ℝ)^(19/50:ℝ):=by positivity
    calc (n:ℝ)*v=1*n*v*1:=by ring
         _≤logSix n*n*v*(1+((max 1 w:ℕ):ℝ)^(19/50:ℝ)):=by gcongr <;> linarith
  push_cast
  nlinarith only [nv,nd,pos,r]
theorem uniform_head_squares_clock:∃ q Rk:ℕ,∃ sch:NLAFixedRankMatrix.Scheme q Rk,∃ K:ℝ,2≤q ∧ 0<K ∧
    ∀ n w d base:ℕ,0<n → w≤16*n → (wholeClock 32 q Rk n w d base+n*(10*d+19)+12:ℕ)≤K*headRate n w d:=by
  obtain ⟨q,Rk,sch,K,hq,pos,bound⟩:=uniform_fast_head_clock
  refine ⟨q,Rk,sch,K+41,hq,by linarith,?_⟩
  intro n w d base hn hw
  have ex:=bound n w d base hn hw
  change (wholeClock 32 q Rk n w d base:ℝ)≤K*headRate n w d at ex
  have price:=row_charge n w d hn
  push_cast at price ⊢
  nlinarith only [ex,price]
end NLARootBatch.ExactHead
end
