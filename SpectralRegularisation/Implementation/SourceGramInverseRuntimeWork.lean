module

public import SpectralRegularisation.Implementation.SourceGramInverseRootWork
public import SpectralRegularisation.Implementation.SourceGramThinRuntimeWork
public import SpectralRegularisation.Implementation.StoredStructuredProductRuntimeWork
public import SpectralRegularisation.Implementation.StructuredInverseArbitraryRuntimeWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramInverseRuntime
open NLAUniformThinProductRuntime

theorem sizeWeight_mono_exponent (n w : ℕ) {α β : ℝ} (h : α ≤ β) :
    sizeWeight n w α ≤ sizeWeight n w β := by
  dsimp only [sizeWeight]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast le_max_left 1 w) (sub_le_sub_right h 2))
    (sq_nonneg _)

theorem doubled_sizeWeight (n w : ℕ) (hw : 1 ≤ w) (ω : ℝ) :
    sizeWeight n (w+w) ω=(2:ℝ)^(ω-2)*sizeWeight n w ω := by
  have hDouble : 1 ≤ w+w := by omega
  simp only [sizeWeight,Nat.max_eq_right hw,Nat.max_eq_right hDouble,Nat.cast_add]
  rw [show (w:ℝ)+(w:ℝ)=2*(w:ℝ) by ring,Real.mul_rpow (by norm_num) (Nat.cast_nonneg w)]
  ring

/-- Every ordinary setup, node, transpose, negation and stack charge outside
the two fast thin products is bounded by a derived quadratic term. -/
theorem gram_clock_quadratic_overhead (q R n w y u v anchor : ℕ) (hw : w ≤ max 1 n) :
    (NLASourceGramProgram.clock q R n w y u v anchor:ℝ) ≤
      (NLASourceGramThinProgram.clock q R n w:ℝ)+
      (NLAStoredStructuredProductProgram.productClock q R (NLASourceGramProgram.productData n w y u v anchor):ℝ)+
      10000*((max 1 n:ℕ):ℝ)^2 := by
  have hn : n ≤ max 1 n := le_max_right _ _
  have hOne : (1:ℝ) ≤ ((max 1 n:ℕ):ℝ) := by exact_mod_cast le_max_left 1 n
  have hN : (n:ℝ) ≤ ((max 1 n:ℕ):ℝ) := by exact_mod_cast hn
  have hN2 : (n:ℝ)^2 ≤ ((max 1 n:ℕ):ℝ)^2 := by
    simpa only [pow_two] using (by exact_mod_cast Nat.mul_self_le_mul_self hn :
      (n:ℝ)*(n:ℝ) ≤ ((max 1 n:ℕ):ℝ)*((max 1 n:ℕ):ℝ))
  have hW2 : (w:ℝ)^2 ≤ ((max 1 n:ℕ):ℝ)^2 := by
    simpa only [pow_two] using (by exact_mod_cast Nat.mul_self_le_mul_self hw :
      (w:ℝ)*(w:ℝ) ≤ ((max 1 n:ℕ):ℝ)*((max 1 n:ℕ):ℝ))
  have hNW : (n:ℝ)*(w:ℝ) ≤ ((max 1 n:ℕ):ℝ)^2 := by
    simpa only [pow_two] using (by exact_mod_cast Nat.mul_le_mul hn hw :
      (n:ℝ)*(w:ℝ) ≤ ((max 1 n:ℕ):ℝ)*((max 1 n:ℕ):ℝ))
  have hW : (w:ℝ) ≤ ((max 1 n:ℕ):ℝ) := by exact_mod_cast hw
  have hN0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hW0 : (0:ℝ) ≤ w := Nat.cast_nonneg _
  simp only [NLASourceGramProgram.clock,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  nlinarith only [hOne,hN,hN2,hW2,hNW,hW,hN0,hW0]

/-- A strict exponent and constant are fixed before all runtime dimensions
and addresses. The width promise is explicit: the computed Gram width2w
fits the existing structured root regime. Semantics and natural clocks above
remain valid for every positive width, outside this rate restriction too. -/
theorem inverseGram_clock_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ)<(q:ℝ)^p) :
    ∃ ω, 2<ω ∧ ω<p ∧ ∃ C>0, ∀ n w y u v anchor : ℕ, 1 ≤ w → w+w ≤ max 1 n →
      (NLASourceGramInverseProgram.clock q R n w y u v anchor:ℝ) ≤ C*sizeWeight n w ω := by
  obtain ⟨ωT,hTwoT,hPT,CT,hCT,hThin⟩ :=
    NLASourceGramThinRuntime.clock_strict_exponent q R p hq hRank hGap
  obtain ⟨ωP,hTwoP,hPP,CP,hCP,hProduct⟩ :=
    NLAStoredStructuredProductRuntime.productClock_strict_exponent q R p hq hRank hGap
  obtain ⟨ωI,hTwoI,hPI,CI,hCI,hInverse⟩ :=
    NLAStructuredInverseArbitraryRuntime.clock_strict_exponent q R p hq hRank hGap
  let ω := max ωT (max ωP ωI)
  have hTω : ωT ≤ ω := le_max_left _ _
  have hPω : ωP ≤ ω := (le_max_left _ _).trans (le_max_right _ _)
  have hIω : ωI ≤ ω := (le_max_right _ _).trans (le_max_right _ _)
  have hTwo : 2<ω := hTwoT.trans_le hTω
  have hp : ω<p := max_lt hPT (max_lt hPP hPI)
  refine ⟨ω,hTwo,hp,CT+CP+CI*(2:ℝ)^(ω-2)+10010,by positivity,?_⟩
  intro n w y u v anchor hw hWidth
  have hwN : w ≤ max 1 n := by omega
  have hWide : w ≤ 16*max 1 n := by omega
  have hThinBound := (hThin n w hWide).trans
    (mul_le_mul_of_nonneg_left (sizeWeight_mono_exponent n w hTω) hCT.le)
  have hProductBound := (hProduct (NLASourceGramProgram.productData n w y u v anchor) hWide).trans
    (mul_le_mul_of_nonneg_left (sizeWeight_mono_exponent n w hPω) hCP.le)
  have hInverseBound := (hInverse n (w+w) (by omega) hWidth).trans
    (mul_le_mul_of_nonneg_left (sizeWeight_mono_exponent n (w+w) hIω) hCI.le)
  rw [doubled_sizeWeight n w hw ω] at hInverseBound
  have hPower : (1:ℝ) ≤ ((max 1 w:ℕ):ℝ)^(ω-2) :=
    Real.one_le_rpow (by exact_mod_cast le_max_left 1 w) (by linarith)
  have hArea : ((max 1 n:ℕ):ℝ)^2 ≤ sizeWeight n w ω := by
    dsimp only [sizeWeight]
    nlinarith only [mul_le_mul_of_nonneg_left hPower (sq_nonneg ((max 1 n:ℕ):ℝ))]
  have hOne : (1:ℝ) ≤ ((max 1 n:ℕ):ℝ) := by exact_mod_cast le_max_left 1 n
  have hUnit : (1:ℝ) ≤ sizeWeight n w ω := by nlinarith only [hOne,hArea]
  have hGramBound := gram_clock_quadratic_overhead q R n w y u v anchor hwN
  dsimp only [NLASourceGramInverseProgram.clock]
  simp only [Nat.cast_add,Nat.cast_ofNat]
  nlinarith only [hThinBound,hProductBound,hInverseBound,hGramBound,hArea,hUnit]

end NLASourceGramInverseRuntime
