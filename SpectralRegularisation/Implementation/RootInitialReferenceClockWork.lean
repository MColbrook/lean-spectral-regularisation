module

public import SpectralRegularisation.Implementation.RootCubicMainLogRateWork

@[expose] public section

/-! Absorb the actual initial controller overhead into the same natural
logarithmic degree12 as the executed seed. The level bound must come
from that seed's actual comparison counter, never from a Main premise. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialReferenceClock
open NLARootSeedOriginalLog NLARootGlobalExponentBudget NLARootCubicMainLogRate

theorem controller_main_clock (C n L : ℕ) (delta : ℝ) (hn : 2 ≤ n)
    (hd : 0 < delta) (hu : delta ≤ 1)
    (hL : (L:ℝ) ≤ logBudget ((n:ℝ)/delta)) :
    (C:ℝ)*((n:ℝ)+1)^2+10000*((n:ℝ)+1)+200*((L:ℝ)+1)+8 ≤
      mainLogCoefficient ((C:ℝ)+10408) 12*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := by
  let N:ℝ:=(n:ℝ)+1
  let G:ℝ:=logBudget ((n:ℝ)/delta)
  have hN : 1 ≤ N := by dsimp [N];have h:=(Nat.cast_nonneg n:0 ≤ (n:ℝ));linarith only [h]
  have hG : 1 ≤ G := (by norm_num : (1:ℝ) ≤ 7).trans (logBudget_ge_seven n delta hn hd hu)
  have hNPow : 1 ≤ N^3 := one_le_pow₀ hN
  have hGPow : 1 ≤ G^12 := one_le_pow₀ hG
  have hGLift : G ≤ G^12 := by
    simpa only [pow_one] using pow_le_pow_right₀ hG (by decide : (1:ℕ) ≤ 12)
  have hLift : N^3 ≤ N^3*G^12 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hGPow (by positivity : 0 ≤ N^3)
  have hMoment : G^12 ≤ N^3*G^12 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hNPow (by positivity : 0 ≤ G^12)
  have hSquare : N^2 ≤ N^3*G^12 :=
    (pow_le_pow_right₀ hN (by decide : (2:ℕ) ≤ 3)).trans hLift
  have hLinear : N ≤ N^3*G^12 := by
    have h:=pow_le_pow_right₀ hN (by decide : (1:ℕ) ≤ 3)
    exact le_trans (by simpa only [pow_one] using h) hLift
  have hOne : 1 ≤ N^3*G^12 := hNPow.trans hLift
  have hLevel : (L:ℝ)+1 ≤ 2*(N^3*G^12) := by
    have hLG : (L:ℝ)+1 ≤ 2*G := by dsimp [G] at *;linarith only [hL,hG]
    exact hLG.trans ((mul_le_mul_of_nonneg_left hGLift (by norm_num)).trans
      (mul_le_mul_of_nonneg_left hMoment (by norm_num)))
  have hOver : (C:ℝ)*N^2+10000*N+200*((L:ℝ)+1)+8 ≤
      ((C:ℝ)+10408)*N^3*G^12 := by
    have hC:=mul_le_mul_of_nonneg_left hSquare (Nat.cast_nonneg C:0 ≤ (C:ℝ))
    have h10000:=mul_le_mul_of_nonneg_left hLinear (by norm_num : (0:ℝ) ≤ 10000)
    have h200:=mul_le_mul_of_nonneg_left hLevel (by norm_num : (0:ℝ) ≤ 200)
    have h8:=mul_le_mul_of_nonneg_left hOne (by norm_num : (0:ℝ) ≤ 8)
    nlinarith only [hC,h10000,h200,h8]
  exact hOver.trans (cubic_log_conversion ((C:ℝ)+10408) 12 n delta (by positivity) hn hd hu)

end NLARootInitialReferenceClock
end
