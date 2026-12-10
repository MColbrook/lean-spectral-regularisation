module

/- Attributed source port of BatchedCoreArbitraryScaleWork; original pinned source SHA256 b5a2096ceba46c4694bff96f4926e97e7aa8199524f619428a0e21b642355bae. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedCallerWork
public import SpectralRegularisation.Implementation.BatchedCoreDyadicOrderWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreArbitraryScale

def logCube (n : ℕ) : ℝ := ((Nat.clog 2 (n+2):ℝ)+8)^3

theorem log_order_bound (n N : ℕ) (hN : N ≤ 32*n) :
    Nat.clog 2 (N+2) ≤ Nat.clog 2 (n+2)+5 := by
  have hp:=Nat.le_pow_clog (by decide : 1<(2:ℕ)) (n+2)
  have hb : N+2 ≤ 2^(Nat.clog 2 (n+2)+5) := by
    calc
      _ ≤ 32*(n+2) := by omega
      _ ≤ 32*2^(Nat.clog 2 (n+2)) := Nat.mul_le_mul_left 32 hp
      _ = _ := by rw [pow_add];norm_num;ring
  exact NLANaturalCeilLog.clog_le_of_le_power (N+2) (Nat.clog 2 (n+2)+5) hb

theorem logCube_bound (n N : ℕ) (hN : N ≤ 32*n) : logCube N ≤ 8*logCube n := by
  have hl:=log_order_bound n N hN
  have hl' : (Nat.clog 2 (N+2):ℝ) ≤ (Nat.clog 2 (n+2):ℝ)+5 := by exact_mod_cast hl
  have h0 : (0:ℝ) ≤ Nat.clog 2 (n+2) := Nat.cast_nonneg _
  have hb : (Nat.clog 2 (N+2):ℝ)+8 ≤ 2*((Nat.clog 2 (n+2):ℝ)+8) := by linarith
  dsimp only [logCube]
  calc
    _ ≤ (2*((Nat.clog 2 (n+2):ℝ)+8))^3 := by gcongr
    _ = _ := by ring

theorem small_power_bound (n N : ℕ) (hN : N ≤ 32*n) :
    (N:ℝ)^(1/16:ℝ) ≤ 32*(n:ℝ)^(1/16:ℝ) := by
  have hN' : (N:ℝ) ≤ 32*(n:ℝ) := by exact_mod_cast hN
  have h32 : (32:ℝ)^(1/16:ℝ) ≤ 32 := by
    have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 32)
      (by norm_num : (1/16:ℝ) ≤ 1)
    simpa only [Real.rpow_one] using h
  calc
    _ ≤ (32*(n:ℝ))^(1/16:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg N) hN' (by norm_num)
    _ = (32:ℝ)^(1/16:ℝ)*(n:ℝ)^(1/16:ℝ) := Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)
    _ ≤ _ := mul_le_mul_of_nonneg_right h32 (by positivity)

theorem envelope_bound (n N W beta : ℕ) (hN : N ≤ 32*n) :
    logCube N*(N:ℝ)*((W:ℝ)+(beta:ℝ))*((N:ℝ)^(1/16:ℝ)+(W:ℝ)^(19/50:ℝ)) ≤
      16384*logCube n*(n:ℝ)*(max W beta:ℝ)*
        ((n:ℝ)^(1/16:ℝ)+(W:ℝ)^(19/50:ℝ)) := by
  have hL:=logCube_bound n N hN
  have hP:=small_power_bound n N hN
  have hN' : (N:ℝ) ≤ 32*(n:ℝ) := by exact_mod_cast hN
  have hw : W+beta ≤ 2*max W beta := by
    have h1:=Nat.le_max_left W beta
    have h2:=Nat.le_max_right W beta
    omega
  have hw' : (W:ℝ)+(beta:ℝ) ≤ 2*(max W beta:ℝ) := by exact_mod_cast hw
  have hPow : (N:ℝ)^(1/16:ℝ)+(W:ℝ)^(19/50:ℝ) ≤
      32*((n:ℝ)^(1/16:ℝ)+(W:ℝ)^(19/50:ℝ)) := by
    have h0 : (0:ℝ) ≤ (W:ℝ)^(19/50:ℝ) := by positivity
    linarith only [hP,h0]
  have hLog0 : 0 ≤ logCube N := by dsimp only [logCube];positivity
  have hLog1 : 0 ≤ logCube n := by dsimp only [logCube];positivity
  calc
    _ ≤ (8*logCube n)*(32*(n:ℝ))*(2*(max W beta:ℝ))*
        (32*((n:ℝ)^(1/16:ℝ)+(W:ℝ)^(19/50:ℝ))) := by gcongr
    _ = _ := by ring

end NLAFFTClientBatchedCoreArbitraryScale
