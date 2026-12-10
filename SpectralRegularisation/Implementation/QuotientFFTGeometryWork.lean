module

public import SpectralRegularisation.Implementation.QuotientFFTCallsWork
public import SpectralRegularisation.Implementation.QuotientFFTStockhamWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTGeometry

theorem dyadic_half (k : ℕ) (hk : 0 < k) : (2^k)/2=2^(k-1) := by
  conv_lhs => rw [show k=(k-1)+1 by omega,pow_succ]
  omega

theorem stage_groups (ell s : ℕ) (hs : s < ell) :
    ((2^(ell-s))/2)*(2^s)=2^(ell-1) := by
  rw [dyadic_half (ell-s) (by omega),←pow_add]
  congr 1
  omega

theorem current_groups (ell s : ℕ) (hs : s ≤ ell) :
    (2^(ell-s))*(2^s)=2^ell := by
  rw [←pow_add]
  congr 1
  omega

theorem next_groups (ell s : ℕ) (hs : s < ell) :
    (2^(ell-s))/2=2^(ell-(s+1)) := by
  rw [dyadic_half (ell-s) (by omega)]
  congr 1

theorem next_width (s : ℕ) : (2^s)*2=2^(s+1) := (pow_succ 2 s).symm

theorem capacity_for_stage (ell s D step : ℕ) (hs : s < ell)
    (hD : step*(2^(ell-1))=D) :
    step*(((2^(ell-s))/2)*(2^s))=D := by rw [stage_groups ell s hs,hD]

theorem stage_volume (ell s D : ℕ) (hs : s < ell) :
    (2*((2^(ell-s))/2)*(2^s))*(2*D)=(2^ell)*(2*D) := by
  have hpow : 2^(ell-s)=2*((2^(ell-s))/2) := by
    rw [dyadic_half (ell-s) (by omega)]
    conv_lhs => rw [show ell-s=(ell-s-1)+1 by omega,pow_succ]
    omega
  rw [←hpow,current_groups ell s (by omega)]

theorem groups_le_length (ell s : ℕ) (hs : s ≤ ell) : 2^(ell-s) ≤ 2^ell := by
  exact Nat.pow_le_pow_right (by decide) (by omega)

end NLAQuotientFFTGeometry
