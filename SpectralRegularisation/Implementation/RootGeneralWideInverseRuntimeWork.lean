module

public import SpectralRegularisation.Implementation.RootGeneralWidePaddingRuntimeWork
public import SpectralRegularisation.Implementation.SourceGramInverseRuntimeWork
public import SpectralRegularisation.Implementation.SourceYInverseRootWork
public import SpectralRegularisation.Implementation.SkinnyDenseRuntimeWork
public import SpectralRegularisation.Implementation.DenseSkinnyRuntimeWork
public import SpectralRegularisation.Implementation.StoredStructuredProductRuntimeWork

@[expose] public section

/-! Extend the Gram inverse and final recovery clock to four times the
matrix order. The exponent and constants still precede the dimensions
and physical addresses. Reuses the decompositions and exponent argument
from SourceGramInverseRuntimeWork and SourceYInverseRuntimeWork. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootGeneralGenerator
open NLAUniformThinProductRuntime NLASourceGramInverseRuntime

theorem wide_gram_overhead (q R n w y u v anchor : ℕ) (hw : w ≤ 4*max 1 n) :
    (NLASourceGramProgram.clock q R n w y u v anchor:ℝ) ≤
      (NLASourceGramThinProgram.clock q R n w:ℝ)+
      (NLAStoredStructuredProductProgram.productClock q R (NLASourceGramProgram.productData n w y u v anchor):ℝ)+
      100000*((max 1 n:ℕ):ℝ)^2 := by
  have hn : n ≤ max 1 n := le_max_right _ _
  have hOne : (1:ℝ) ≤ ((max 1 n:ℕ):ℝ) := by exact_mod_cast le_max_left 1 n
  let M : ℝ:=((max 1 n:ℕ):ℝ)
  have hN : (n:ℝ) ≤ M := by dsimp only [M];exact_mod_cast hn
  have hW : (w:ℝ) ≤ 4*M := by dsimp only [M];exact_mod_cast hw
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hN2 : (n:ℝ)^2 ≤ M^2 := by
    nlinarith only [mul_le_mul hN hN (Nat.cast_nonneg n) hM]
  have hW2 : (w:ℝ)^2 ≤ 16*M^2 := by
    nlinarith only [mul_le_mul hW hW (Nat.cast_nonneg w) (by positivity : 0≤4*M)]
  have hNW : (n:ℝ)*(w:ℝ) ≤ 4*M^2 := by
    nlinarith only [mul_le_mul hN hW (Nat.cast_nonneg w) hM]
  dsimp only [M] at hN hW hN2 hW2 hNW
  have hN0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hW0 : (0:ℝ) ≤ w := Nat.cast_nonneg _
  simp only [NLASourceGramProgram.clock,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  nlinarith only [hOne,hN,hN2,hW2,hNW,hW,hN0,hW0]

theorem wide_gram_inverse (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ)<(q:ℝ)^p) :
    ∃ ω, 2<ω ∧ ω<p ∧ ∃ C>0, ∀ n w y u v anchor : ℕ, 1 ≤ w → w ≤ 4*max 1 n →
      (NLASourceGramInverseProgram.clock q R n w y u v anchor:ℝ) ≤ C*sizeWeight n w ω := by
  obtain ⟨ωT,hTwoT,hPT,CT,hCT,hThin⟩ :=
    NLASourceGramThinRuntime.clock_strict_exponent q R p hq hRank hGap
  obtain ⟨ωP,hTwoP,hPP,CP,hCP,hProduct⟩ :=
    NLAStoredStructuredProductRuntime.productClock_strict_exponent q R p hq hRank hGap
  obtain ⟨ωI,hTwoI,hPI,CI,hCI,hInverse⟩ :=
    wide_structured_inverse q R p hq hRank hGap
  let ω := max ωT (max ωP ωI)
  have hTω : ωT ≤ ω := le_max_left _ _
  have hPω : ωP ≤ ω := (le_max_left _ _).trans (le_max_right _ _)
  have hIω : ωI ≤ ω := (le_max_right _ _).trans (le_max_right _ _)
  have hTwo : 2<ω := hTwoT.trans_le hTω
  have hp : ω<p := max_lt hPT (max_lt hPP hPI)
  refine ⟨ω,hTwo,hp,CT+CP+CI*(2:ℝ)^(ω-2)+100010,by positivity,?_⟩
  intro n w y u v anchor hw hWidth
  have doubled : w+w ≤ 8*max 1 n := by omega
  have hWide : w ≤ 16*max 1 n := by omega
  have hThinBound := (hThin n w hWide).trans
    (mul_le_mul_of_nonneg_left (sizeWeight_mono_exponent n w hTω) hCT.le)
  have hProductBound := (hProduct (NLASourceGramProgram.productData n w y u v anchor) hWide).trans
    (mul_le_mul_of_nonneg_left (sizeWeight_mono_exponent n w hPω) hCP.le)
  have hInverseBound := (hInverse n (w+w) (by omega) doubled).trans
    (mul_le_mul_of_nonneg_left (sizeWeight_mono_exponent n (w+w) hIω) hCI.le)
  rw [doubled_sizeWeight n w hw ω] at hInverseBound
  have hPower : (1:ℝ) ≤ ((max 1 w:ℕ):ℝ)^(ω-2) :=
    Real.one_le_rpow (by exact_mod_cast le_max_left 1 w) (by linarith)
  have hArea : ((max 1 n:ℕ):ℝ)^2 ≤ sizeWeight n w ω := by
    dsimp only [sizeWeight]
    nlinarith only [mul_le_mul_of_nonneg_left hPower (sq_nonneg ((max 1 n:ℕ):ℝ))]
  have hOne : (1:ℝ) ≤ ((max 1 n:ℕ):ℝ) := by exact_mod_cast le_max_left 1 n
  have hUnit : (1:ℝ) ≤ sizeWeight n w ω := by nlinarith only [hOne,hArea]
  have hGramBound := wide_gram_overhead q R n w y u v anchor hWidth
  dsimp only [NLASourceGramInverseProgram.clock]
  simp only [Nat.cast_add,Nat.cast_ofNat]
  nlinarith only [hThinBound,hProductBound,hInverseBound,hGramBound,hArea,hUnit]

theorem wide_recovery_overhead (q R n w y u v anchor : ℕ) (hw : w ≤ 4*max 1 n) :
    (NLASourceYInverseProgram.clock q R n w y u v anchor:ℝ) ≤
      (NLASourceGramInverseProgram.clock q R n w y u v anchor:ℝ)+
      (NLADenseSkinnyRoot.rootClock q R n (w+w):ℝ)+
      (NLASkinnyDenseProgram.rootClock q R n (w+w):ℝ)+
      (NLAStoredStructuredProductProgram.productClock q R
        (NLASourceYInverseProgram.productData n w y u v anchor):ℝ)+
      100000*((max 1 n:ℕ):ℝ)^2 := by
  have hn : n ≤ max 1 n := le_max_right _ _
  have hOne : (1:ℝ) ≤ ((max 1 n:ℕ):ℝ) := by exact_mod_cast le_max_left 1 n
  let M : ℝ:=((max 1 n:ℕ):ℝ)
  have hN : (n:ℝ) ≤ M := by dsimp only [M];exact_mod_cast hn
  have hW : (w:ℝ) ≤ 4*M := by dsimp only [M];exact_mod_cast hw
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hN2 : (n:ℝ)^2 ≤ M^2 := by
    nlinarith only [mul_le_mul hN hN (Nat.cast_nonneg n) hM]
  have hW2 : (w:ℝ)^2 ≤ 16*M^2 := by
    nlinarith only [mul_le_mul hW hW (Nat.cast_nonneg w) (by positivity : 0≤4*M)]
  have hNW : (n:ℝ)*(w:ℝ) ≤ 4*M^2 := by
    nlinarith only [mul_le_mul hN hW (Nat.cast_nonneg w) hM]
  dsimp only [M] at hN hW hN2 hW2 hNW
  have hN0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hW0 : (0:ℝ) ≤ w := Nat.cast_nonneg _
  simp only [NLASourceYInverseProgram.clock,NLASourceRecoveryFactorCall.factorClock,
    NLASourceInverseFactorProgram.clock,NLASourceSavedAdjointPaddingProgram.paddingClock,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  nlinarith only [hOne,hN,hW,hN2,hW2,hNW,hN0,hW0]

theorem wide_recovery_inverse (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ)<(q:ℝ)^p) :
    ∃ ω, 2<ω ∧ ω<p ∧ ∃ C>0, ∀ n w y u v anchor : ℕ, 1 ≤ w → w ≤ 4*max 1 n →
      (NLASourceYInverseProgram.clock q R n w y u v anchor:ℝ) ≤ C*sizeWeight n w ω := by
  obtain ⟨ωI,hTwoI,hPI,CI,hCI,hInverse⟩ :=
    wide_gram_inverse q R p hq hRank hGap
  obtain ⟨ωD,hTwoD,hPD,CD,hCD,hDense⟩ :=
    NLADenseSkinnyRuntime.rootClock_strict_exponent q R p hq hRank hGap
  obtain ⟨ωS,hTwoS,hPS,CS,hCS,hSkinny⟩ :=
    NLASkinnyDenseRuntime.rootClock_strict_exponent q R p hq hRank hGap
  obtain ⟨ωP,hTwoP,hPP,CP,hCP,hProduct⟩ :=
    NLAStoredStructuredProductRuntime.productClock_strict_exponent q R p hq hRank hGap
  let ω := max ωI (max ωD (max ωS ωP))
  have hIω : ωI ≤ ω := le_max_left _ _
  have hDω : ωD ≤ ω := (le_max_left _ _).trans (le_max_right _ _)
  have hSω : ωS ≤ ω := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hPω : ωP ≤ ω := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hTwo : 2<ω := hTwoI.trans_le hIω
  have hp : ω<p := max_lt hPI (max_lt hPD (max_lt hPS hPP))
  refine ⟨ω,hTwo,hp,CI+(CD+CS+CP)*(2:ℝ)^(ω-2)+100000,by positivity,?_⟩
  intro n w y u v anchor hw hWidth
  have hWide : w+w ≤ 16*max 1 n := by omega
  have hIBound := (hInverse n w y u v anchor hw hWidth).trans
    (mul_le_mul_of_nonneg_left (sizeWeight_mono_exponent n w hIω) hCI.le)
  have hDBound := (hDense n (w+w) hWide).trans
    (mul_le_mul_of_nonneg_left (sizeWeight_mono_exponent n (w+w) hDω) hCD.le)
  have hSBound := (hSkinny n (w+w) hWide).trans
    (mul_le_mul_of_nonneg_left (sizeWeight_mono_exponent n (w+w) hSω) hCS.le)
  have hPBound := (hProduct (NLASourceYInverseProgram.productData n w y u v anchor) hWide).trans
    (mul_le_mul_of_nonneg_left (sizeWeight_mono_exponent n (w+w) hPω) hCP.le)
  rw [doubled_sizeWeight n w hw ω] at hDBound hSBound hPBound
  have hPower : (1:ℝ) ≤ ((max 1 w:ℕ):ℝ)^(ω-2) :=
    Real.one_le_rpow (by exact_mod_cast le_max_left 1 w) (by linarith)
  have hArea : ((max 1 n:ℕ):ℝ)^2 ≤ sizeWeight n w ω := by
    dsimp only [sizeWeight]
    nlinarith only [mul_le_mul_of_nonneg_left hPower (sq_nonneg ((max 1 n:ℕ):ℝ))]
  have hOverhead := wide_recovery_overhead q R n w y u v anchor hWidth
  nlinarith only [hIBound,hDBound,hSBound,hPBound,hOverhead,hArea]


/-- The physical auxiliary generator has rank r+2, with no additional small-rank hypothesis. -/
theorem all_source_widths (n r : ℕ) (hr : r ≤ n) : r+2 ≤ 4*max 1 n := by
  have a:=le_max_left 1 n
  have b:=le_max_right 1 n
  omega

end NLARootGeneralGenerator
end
