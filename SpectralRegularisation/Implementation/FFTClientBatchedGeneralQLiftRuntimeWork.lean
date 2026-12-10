module

/- Attributed logarithmic adaptation of BatchedGeneralQLiftRuntimeWork.lean; original source
SHA256 a8c5a787eb1e30493d7a2cf75b5e8996199dd7d2a1c68413cdf5aee9302b6345. Uses the checked
quotient-FFT clocks, retaining coefficient logarithms and a literal linear coefficient
count. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQLiftDataWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreArbitraryRuntimeWork

@[expose] public section

/-! The charged lift overhead and its constant-factor coefficient-order
scaling. The existing unconditional fixed backend is chosen before every
runtime layout. No rank or RHS dimension is padded. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQLiftRuntime
open NLAFFTClientBatchedGeneralQLiftData NLABatchedGeneralQOrderLift
open NLAFFTClientBatchedCoreArbitraryClockEnvelope NLAFFTClientBatchedCoreArbitraryLogScale

def extraClock (L : Layout) : ℕ :=
  L.width*(8*order L.n+12*truncation L.n+41)+
    L.rhs*(8*order L.n+12*L.n+41)+L.rhs*(20*quotientCount L.n+41)+
      L.rhs*(11*quotientCount L.n+17)+277

def modelClock (K q R : ℕ) (L : Layout) : ℕ :=
  NLAFFTClientBatchedCoreArbitraryExecution.clock K q R (coreLayout L)+extraClock L

def sourceEnvelope (L : Layout) : ℝ :=
  logSix L.n*(L.n:ℝ)*(max (max 1 L.width) L.rhs:ℝ)*
    ((1:ℝ)+(max 1 L.width:ℝ)^(19/50:ℝ))

theorem extra_clock_nat (L : Layout) :
    extraClock L ≤ 500*order L.n*max (max 1 L.width) L.rhs := by
  let B:=max (max 1 L.width) L.rhs
  have hH:=order_positive L.n
  have hn:=weight_count_le L.n
  have hh:=truncation_le L.n
  have hQ : quotientCount L.n ≤ order L.n := by
    dsimp only [quotientCount,order]
    omega
  have hW : L.width ≤ B := (Nat.le_max_right 1 L.width).trans (Nat.le_max_left _ _)
  have hB : L.rhs ≤ B := Nat.le_max_right _ _
  have h1 : 1 ≤ B := (Nat.le_max_left 1 L.width).trans (Nat.le_max_left _ _)
  have hA : 8*order L.n+12*truncation L.n+41 ≤ 61*order L.n := by omega
  have hC : 8*order L.n+12*L.n+41 ≤ 61*order L.n := by omega
  have hD : 20*quotientCount L.n+41 ≤ 61*order L.n := by omega
  have hE : 11*quotientCount L.n+17 ≤ 28*order L.n := by omega
  have hWA:=Nat.mul_le_mul hW hA
  have hBC:=Nat.mul_le_mul hB hC
  have hBD:=Nat.mul_le_mul hB hD
  have hBE:=Nat.mul_le_mul hB hE
  have hMass : order L.n ≤ order L.n*B := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (order L.n) h1
  have hMass1 : 1 ≤ order L.n*B := by nlinarith only [hH,hMass]
  change extraClock L ≤ 500*order L.n*B
  dsimp only [extraClock]
  nlinarith only [hWA,hBC,hBD,hBE,hMass,hMass1]

theorem extra_clock_bound (L : Layout) :
    (extraClock L:ℝ) ≤ 500*NLAFFTClientBatchedCoreArbitraryClockEnvelope.sourceEnvelope (coreLayout L) := by
  have hNat:=extra_clock_nat L
  have hReal : (extraClock L:ℝ) ≤ 500*(order L.n:ℝ)*(max (max 1 L.width) L.rhs:ℝ) := by
    exact_mod_cast hNat
  have hE:=envelope_ge (coreLayout L) (order_positive L.n)
  change (order L.n:ℝ)*(max (max 1 L.width) L.rhs:ℝ) ≤ _ at hE
  nlinarith only [hReal,hE]

theorem envelope_scale (L : Layout) (hn : 0<L.n) :
    NLAFFTClientBatchedCoreArbitraryClockEnvelope.sourceEnvelope (coreLayout L) ≤ 16384*sourceEnvelope L := by
  have hH : order L.n ≤ 32*L.n := by dsimp only [order];omega
  have hMax : max (max 1 L.width) L.rhs ≤ max 1 L.width+L.rhs := by omega
  have hMax' : (max (max 1 L.width) L.rhs:ℝ) ≤ (max 1 L.width:ℝ)+(L.rhs:ℝ) := by
    exact_mod_cast hMax
  calc
    _ ≤ logSix (order L.n)*(order L.n:ℝ)*((max 1 L.width:ℝ)+(L.rhs:ℝ))*
        ((1:ℝ)+(max 1 L.width:ℝ)^(19/50:ℝ)) := by
      dsimp only [NLAFFTClientBatchedCoreArbitraryClockEnvelope.sourceEnvelope,coreLayout]
      gcongr <;> dsimp only [NLAFFTClientBatchedCoreArbitraryLogScale.logSix] <;> positivity
    _ ≤ 16384*sourceEnvelope L := by
      simpa only [sourceEnvelope,Nat.cast_add,Nat.cast_max,Nat.cast_one,mul_assoc] using
        envelope_bound L.n (order L.n) (max 1 L.width) L.rhs hH

theorem exists_uniform_clock :
    ∃ q R : ℕ,∃ scheme : NLAFixedRankMatrix.Scheme q R,∃ C : ℝ,2 ≤ q ∧ 0<C ∧
      ∀ L : Layout,0<L.n → L.width ≤ 16*L.n →
        (modelClock 32 q R L:ℝ) ≤ C*sourceEnvelope L := by
  obtain ⟨q,R,scheme,C,hq,hC,hClock⟩:=NLAFFTClientBatchedCoreArbitraryRuntime.exists_uniform_clock
  refine ⟨q,R,scheme,(C+500)*16384,hq,by positivity,?_⟩
  intro L hn hw
  obtain ⟨hN,hW,hm,hP⟩:=core_rate_domain L hw
  have hc:=hClock (coreLayout L) hN hW hm hP
  have he:=extra_clock_bound L
  have hs:=envelope_scale L hn
  calc
    (modelClock 32 q R L:ℝ) ≤ (C+500)*NLAFFTClientBatchedCoreArbitraryClockEnvelope.sourceEnvelope (coreLayout L) := by
      simp only [modelClock,Nat.cast_add]
      nlinarith only [hc,he]
    _ ≤ (C+500)*(16384*sourceEnvelope L) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

end NLAFFTClientBatchedGeneralQLiftRuntime
