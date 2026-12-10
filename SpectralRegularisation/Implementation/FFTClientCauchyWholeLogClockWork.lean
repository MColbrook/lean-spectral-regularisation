module

/- One fixed rational scheme and one constant precede all dimensions and
   addresses. The actual Whole integer clock has a literal linear degree
   factor and an explicit sixth power of a ceiling logarithm. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyScalarClockBoundsWork
public import SpectralRegularisation.Implementation.FFTClientGeneralQClockBridgesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientCauchyWholeLogClock
open NLAFFTClientScalarLogBounds NLAFFTClientBatchedCoreArbitraryLogScale
open NLAFFTClientCauchyScalarClockBounds NLAFFTClientCauchyDenseProgram
open NLAFFTClientCauchyDenseTailData NLAFFTClientGeneralQClockBridges

def envelope (n w r : ℕ) : ℝ :=
  logSix n*(n:ℝ)*((max (max 1 w) r:ℕ):ℝ)*
    (1+((max 1 w:ℕ):ℝ)^(19/50:ℝ))

theorem base_envelope (n w r : ℕ) :
    logSix n*(n:ℝ)*((max (max 1 w) r:ℕ):ℝ) ≤ envelope n w r := by
  have hp : 1≤(1:ℝ)+((max 1 w:ℕ):ℝ)^(19/50:ℝ) :=
    le_add_of_nonneg_right (by positivity)
  unfold envelope
  exact le_mul_of_one_le_right (by unfold logSix; positivity) hp

theorem envelope_ge (n w r : ℕ) :
    (n:ℝ)*((max (max 1 w) r:ℕ):ℝ) ≤ envelope n w r := by
  have hlog := logSix_ge_one n
  calc
    _ = 1*(n:ℝ)*((max (max 1 w) r:ℕ):ℝ) := by ring
    _ ≤ logSix n*(n:ℝ)*((max (max 1 w) r:ℕ):ℝ) := by gcongr
    _ ≤ _ := base_envelope n w r

theorem envelope_ge_one (n w r : ℕ) (hn : 0<n) : 1≤envelope n w r := by
  have hB : 1≤max (max 1 w) r := (Nat.le_max_left 1 w).trans (Nat.le_max_left _ _)
  have hm : 1≤n*max (max 1 w) r := Nat.mul_pos hn hB
  have hmR : (1:ℝ)≤(n:ℝ)*((max (max 1 w) r:ℕ):ℝ) := by exact_mod_cast hm
  exact hmR.trans (envelope_ge n w r)

theorem degree_factor_bound (n : ℕ) (hn : 0<n) :
    (degreeFactor n:ℝ) ≤ 3*logSix n*(n:ℝ) := by
  have hN : (n+2:ℕ)≤(3:ℝ)*(n:ℝ) := by exact_mod_cast (show n+2≤3*n by omega)
  have hJ : (1:ℝ)≤logSize (n+2) := by
    exact_mod_cast (show 1≤logSize (n+2) from (by decide : 1≤8).trans (logSize_ge _))
  have h56 : (logSize (n+2):ℝ)^5 ≤ (logSize (n+2):ℝ)^6 :=
    pow_le_pow_right₀ hJ (by decide)
  have heq : (degreeFactor n:ℝ)=(n+2:ℕ)*(logSize (n+2):ℝ)^5 := by
    simp only [degreeFactor,Nat.cast_mul,Nat.cast_pow]
  rw [heq]
  calc
    _ ≤ (3*(n:ℝ))*(logSize (n+2):ℝ)^6 := by gcongr
    _ = _ := by unfold logSix; ring

theorem overhead_envelope (n w r : ℕ) (hn : 0<n) :
    ((wholeConstant*(w+r+1)*degreeFactor n:ℕ):ℝ) ≤
      9*(wholeConstant:ℝ)*envelope n w r := by
  let B := max (max 1 w) r
  have hBW : w≤B := (Nat.le_max_right 1 w).trans (Nat.le_max_left _ _)
  have hBR : r≤B := Nat.le_max_right _ _
  have hB1 : 1≤B := (Nat.le_max_left 1 w).trans (Nat.le_max_left _ _)
  have hSum : (w+r+1:ℕ)≤(3:ℝ)*(B:ℝ) := by exact_mod_cast (show w+r+1≤3*B by omega)
  have hDegree := degree_factor_bound n hn
  calc
    _ = (wholeConstant:ℝ)*(w+r+1:ℕ)*(degreeFactor n:ℝ) := by push_cast; ring
    _ ≤ (wholeConstant:ℝ)*(3*(B:ℝ))*(3*logSix n*(n:ℝ)) := by gcongr
    _ = 9*(wholeConstant:ℝ)*(logSix n*(n:ℝ)*(B:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (base_envelope n w r) (by positivity)

theorem remainder_envelope (n w r base : ℕ) :
    NLAFFTClientBatchedGeneralQLiftRuntime.sourceEnvelope
      (NLAFFTClientBatchedGeneralQQuotientData.liftLayout (remainderLayout n w r base)) =
        envelope n w r := by
  dsimp only [NLAFFTClientBatchedGeneralQLiftRuntime.sourceEnvelope,
    NLAFFTClientBatchedGeneralQQuotientData.liftLayout,remainderLayout,envelope]
  simp only [Nat.cast_max,Nat.cast_one]

theorem exists_uniform_clock :
    ∃ q R : ℕ,∃ scheme : NLAFixedRankMatrix.Scheme q R,∃ C : ℝ,
      2≤q ∧ q*q≤R ∧ (R:ℝ)<(q:ℝ)^(119/50:ℝ) ∧ 0<C ∧
      ∀ n w r base : ℕ,0<n → w≤16*n →
        (wholeClock 32 q R n w r base:ℝ) ≤ C*envelope n w r := by
  obtain ⟨q,R,scheme,Cq,hq,hRank,hGap,hCq,hRem⟩ :=
    NLAFFTClientBatchedGeneralQRemainderRuntime.exists_uniform_clock
  refine ⟨q,R,scheme,Cq+9*(wholeConstant:ℝ),hq,hRank,hGap,by positivity,?_⟩
  intro n w r base hn hw
  have hRemBound := hRem (remainderLayout n w r base) (by exact hn) (by exact hw)
  have hR : (NLAFFTClientBatchedGeneralQRemainderExecution.remainderClock 32 q R
      (remainderLayout n w r base):ℝ) ≤ Cq*envelope n w r := by
    rw [←remainder_clock_eq]
    simpa only [remainder_envelope] using hRemBound
  have hNat := whole_overhead 32 q R n w r base hn
  have hReal : (wholeClock 32 q R n w r base:ℝ) ≤
      (NLAFFTClientBatchedGeneralQRemainderExecution.remainderClock 32 q R
        (remainderLayout n w r base):ℝ)+((wholeConstant*(w+r+1)*degreeFactor n:ℕ):ℝ) := by
    exact_mod_cast hNat
  have hOver := overhead_envelope n w r hn
  nlinarith only [hReal,hR,hOver]

end NLAFFTClientCauchyWholeLogClock
