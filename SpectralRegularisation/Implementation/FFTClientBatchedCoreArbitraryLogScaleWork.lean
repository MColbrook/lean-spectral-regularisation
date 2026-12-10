module

/- Scaling the proved logarithmic degree factor under the actually
   computed dyadic padding bound.  The integer order bound is reused from
   the attributed arbitrary-order frontend; this lemma proves no execution. -/
public import SpectralRegularisation.Implementation.FFTClientScalarLogBoundsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchedCoreArbitraryLogScale
open NLAFFTClientScalarLogBounds

def logSix (n : ℕ) : ℝ := (logSize (n+2):ℝ)^6

theorem logSix_ge_one (n : ℕ) : 1 ≤ logSix n := by
  have h := Nat.pow_le_pow_left ((by decide : 1 ≤ 8).trans (logSize_ge (n+2))) 6
  simp only [one_pow] at h
  unfold logSix
  exact_mod_cast h

theorem envelope_bound (n N G beta : ℕ) (hN : N ≤ 32*n) :
    logSix N*(N:ℝ)*(G+beta:ℕ)*(1+(G:ℝ)^(19/50:ℝ)) ≤
      16384*(logSix n*(n:ℝ)*(max G beta:ℕ)*(1+(G:ℝ)^(19/50:ℝ))) := by
  have hn := Nat.le_pow_clog (by decide : 1 < 2) (n+4)
  have hpow : N+4 ≤ 2^(Nat.clog 2 (n+4)+5) := by
    rw [pow_add]
    norm_num
    omega
  have hclog := Nat.clog_le_of_le_pow hpow
  have hlog : logSize (N+2) ≤ 2*logSize (n+2) := by
    change Nat.clog 2 (N+4)+8 ≤ 2*(Nat.clog 2 (n+4)+8)
    omega
  have hlogReal : (logSize (N+2):ℝ) ≤ 2*(logSize (n+2):ℝ) := by exact_mod_cast hlog
  have hlogPower : logSix N ≤ 64*logSix n := by
    dsimp only [logSix]
    calc
      _ ≤ (2*(logSize (n+2):ℝ))^6 := by gcongr
      _ = _ := by ring
  have hNReal : (N:ℝ) ≤ 32*(n:ℝ) := by exact_mod_cast hN
  have hsum : G+beta ≤ 2*max G beta := by
    have hg := Nat.le_max_left G beta
    have hb := Nat.le_max_right G beta
    omega
  have hsumReal : (G+beta:ℕ) ≤ 2*((max G beta:ℕ):ℝ) := by exact_mod_cast hsum
  have hlognonneg : 0 ≤ logSix n := by unfold logSix; positivity
  have hz : 0 ≤ logSix n*(n:ℝ)*(max G beta:ℕ)*(1+(G:ℝ)^(19/50:ℝ)) := by
    dsimp only [logSix]
    positivity
  calc
    _ ≤ (64*logSix n)*(32*(n:ℝ))*(2*((max G beta:ℕ):ℝ))*(1+(G:ℝ)^(19/50:ℝ)) := by gcongr
    _ = 4096*(logSix n*(n:ℝ)*(max G beta:ℕ)*(1+(G:ℝ)^(19/50:ℝ))) := by ring
    _ ≤ _ := by nlinarith only [hz]

end NLAFFTClientBatchedCoreArbitraryLogScale

