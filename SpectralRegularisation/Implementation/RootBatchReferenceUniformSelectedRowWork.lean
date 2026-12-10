module

public import SpectralRegularisation.Implementation.RootBatchReferenceSelectedRowPriceWork
public import SpectralRegularisation.Implementation.RootAssemblyQFinalBitsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.ReferencePrecision NLARootBatch.FinalQ
  NLARootLocalStagePotential

/-- The logged address charge and the original numerator width remain explicit.
The precision sum contributes only linear work in n times the level. -/
theorem selected_row_price_uniform (p:Parameters) (w front:ℕ):
    selectedRowPrice p.n p.L (finalBits p.n) w front≤
      4000000*(p.n*p.L+(p.L+10)*((w+1)^2+Nat.clog 2 (front+1)+p.L+1)):=by
  let L:=p.L
  let n:=p.n
  let J:=Nat.clog 2 (front+1)
  have hl:1≤L:=p.level_positive
  have hn:2≤n:=p.order
  have powN:n≤(2:ℕ)^L:=by exact_mod_cast (level_floors p).1
  have powL:L≤(2:ℕ)^L:=Nat.le_of_lt L.lt_two_pow_self
  have powN2:(2:ℕ)^L≤2^(2*L):=Nat.pow_le_pow_right (by decide) (by omega)
  have square:n*L≤(2:ℕ)^(2*L):=by rw [two_mul,pow_add];exact Nat.mul_le_mul powN powL
  have small:n≤(2:ℕ)^(2*L):=powN.trans powN2
  have unit:1≤(2:ℕ)^(2*L):=Nat.one_le_pow _ _ (by decide)
  have numeric:26*(322*n*L)+n+1≤(2:ℕ)^(14+2*L):=by
    rw [pow_add];norm_num
    linarith only [square,small,unit]
  have maxLog (y:ℕ) (h:y≤26*(322*n*L)+n):
      Nat.clog 2 (max front y+1)≤J+14+2*L:=by
    apply Nat.clog_le_of_le_pow
    rcases le_total front y with fy|yf
    · rw [max_eq_right fy]
      exact (Nat.add_le_add_right h 1).trans (numeric.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    · rw [max_eq_left yf]
      exact (Nat.le_pow_clog (by decide) (front+1)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have low:Nat.clog 2 (322*n)≤L+9:=by
    apply Nat.clog_le_of_le_pow
    rw [pow_add];norm_num
    omega
  have bits:finalBits n≤4*L:=Nat.mul_le_mul_left 4 (level_floors p).2.1
  have bcap:26*finalBits n+n≤26*(322*n*L)+n:=by
    have pos:=Nat.mul_le_mul_right L (show 1≤n by omega)
    nlinarith only [bits,pos]
  have gm:=maxLog (26*(322*n*L)+n) le_rfl
  have fm:=maxLog (26*finalBits n+n) bcap
  have basisB:=Nat.mul_le_mul_left n bits
  have nL:n≤n*L:=by simpa using Nat.mul_le_mul_left n hl
  have prod:=Nat.mul_le_mul (Nat.add_le_add_right low 1)
    (show 15*(11*Nat.clog 2 (max front (26*(322*n*L)+n)+1)+17)+43+400*(w+1)^2≤
      15*(11*(J+14+2*L)+17)+43+400*(w+1)^2 by omega)
  change selectedRowPrice n L (finalBits n) w front≤4000000*(n*L+(L+10)*((w+1)^2+J+L+1))
  unfold selectedRowPrice basisProductCost
  nlinarith only [prod,basisB,fm,nL,hl,hn,Nat.zero_le (L*J),Nat.zero_le J,Nat.zero_le (L*L),
    Nat.zero_le (L*w*w),Nat.zero_le (L*w),Nat.zero_le (w*w),Nat.zero_le w,Nat.zero_le (n*L)]
end NLARootBatch.ReferenceTransport
end
