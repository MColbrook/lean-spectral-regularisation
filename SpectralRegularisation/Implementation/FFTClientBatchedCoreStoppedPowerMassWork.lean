module

/- Attributed source port of BatchedCoreStoppedPowerMassWork; original pinned source SHA256 5fddb1d46a462d9f539134a43f20097edfeec2ec8f23dbb9aa7c1a09dad37fb2. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedGridClockWork

@[expose] public section

/-! Algebraic absorption for the already charged separated square budget.
This lemma is not itself an execution or whole-loop runtime assertion. -/
namespace NLAFFTClientBatchedCoreStoppedPowerMass

theorem separated_mass (g H n G a omega : ℝ) (hg : 1 ≤ g) (hH : 1 ≤ H)
    (hMass : g*H ≤ n) (hCap : g ≤ G) (ha : 1 ≤ a) (ha2 : a ≤ 2) (hOmega : 2 ≤ omega) :
    (g*g+1)*(H+2)^a+(H+2)*g^omega ≤
      32*g*n*(n^(a-1)+G^(omega-2)) := by
  have hgp : 0<g := by linarith
  have hHp : 0<H := by linarith
  have hGn : 0<G := hgp.trans_le hCap
  have hHn : H ≤ n := by nlinarith only [hg,hH,hMass]
  have hn : 0<n := hHp.trans_le hHn
  have hS : H+2 ≤ 3*H := by linarith
  have ha0 : 0 ≤ a := by linarith
  have he : 0 ≤ a-1 := by linarith
  have hr : 0 ≤ omega-2 := by linarith
  have hPowS : (H+2)^a ≤ 9*H^a := by
    have hb:=Real.rpow_le_rpow (show 0 ≤ H+2 by positivity) hS ha0
    have h3 : (3:ℝ)^a ≤ 9 := by
      have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) ha2
      norm_num [Real.rpow_two] at h
      exact h
    calc
      _ ≤ (3*H)^a := hb
      _ = (3:ℝ)^a*H^a := Real.mul_rpow (by norm_num) (le_of_lt hHp)
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (le_of_lt hHp) _)
  have hG2 : g*g+1 ≤ 2*(g*g) := by nlinarith only [hg]
  have hHfactor : H^a=H*H^(a-1) := by
    calc
      _ = H^((1:ℝ)+(a-1)) := by congr 1;ring
      _ = H^(1:ℝ)*H^(a-1) := Real.rpow_add hHp _ _
      _ = _ := by rw [Real.rpow_one]
  have hNpower : H^(a-1) ≤ n^(a-1) := Real.rpow_le_rpow (le_of_lt hHp) hHn he
  have hFirst : (g*g+1)*(H+2)^a ≤ 18*g*n*n^(a-1) := by
    calc
      _ ≤ (2*(g*g))*(9*H^a) := mul_le_mul hG2 hPowS (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = 18*g*(g*H)*H^(a-1) := by rw [hHfactor];ring
      _ ≤ _ := by gcongr
  have hGfactor : g^omega=g*g*g^(omega-2) := by
    calc
      _ = g^((2:ℝ)+(omega-2)) := by congr 1;ring
      _ = g^(2:ℝ)*g^(omega-2) := Real.rpow_add hgp _ _
      _ = _ := by rw [Real.rpow_two];ring
  have hGpower : g^(omega-2) ≤ G^(omega-2) := Real.rpow_le_rpow (le_of_lt hgp) hCap hr
  have hSecond : (H+2)*g^omega ≤ 3*g*n*G^(omega-2) := by
    calc
      _ ≤ (3*H)*g^omega := mul_le_mul_of_nonneg_right hS (Real.rpow_nonneg (le_of_lt hgp) _)
      _ = 3*g*(g*H)*g^(omega-2) := by rw [hGfactor];ring
      _ ≤ _ := by gcongr
  have hA : 0 ≤ g*n*n^(a-1) := by positivity
  have hB : 0 ≤ g*n*G^(omega-2) := by positivity
  nlinarith only [hFirst,hSecond,hA,hB]

end NLAFFTClientBatchedCoreStoppedPowerMass
