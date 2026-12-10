module

public import SpectralRegularisation.Implementation.StructuredInverseSchurRootWork
public import SpectralRegularisation.Implementation.LiveSchurUpdateRuntimeWork
public import SpectralRegularisation.Implementation.ThinNodeMaterializeRuntimeWork
public import SpectralRegularisation.Implementation.StoredStructuredProductRuntimeWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseSchurRuntime
open NLAStructuredInverseSchurProgram NLAUniformThinProductRuntime

theorem sizeWeight_mono (n w : ℕ) (a b : ℝ) (hab : a ≤ b) :
    sizeWeight n w a ≤ sizeWeight n w b := by
  apply mul_le_mul_of_nonneg_left
  · exact Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast le_max_left 1 w : (1:ℝ) ≤ ((max 1 w:ℕ):ℝ)) (by linarith)
  · exact sq_nonneg _

theorem schurClock_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ ω, 2 < ω ∧ ω < p ∧ ∃ C > 0, ∀ d : Data, d.w ≤ 16*max 1 d.n →
      (schurClock q R d:ℝ) ≤ C*sizeWeight d.n d.w ω := by
  obtain ⟨ωL,hTwoL,hPL,CL,hCL,hLive⟩ :=
    NLALiveSchurUpdateRuntime.liveClock_strict_exponent q R p hq hRank hGap
  obtain ⟨ωM,hTwoM,hPM,CM,hCM,hMaterialize⟩ :=
    NLAThinNodeMaterializeRuntime.materializeClock_strict_exponent q R p hq hRank hGap
  obtain ⟨ωP,hTwoP,hPP,CP,hCP,hProduct⟩ :=
    NLAStoredStructuredProductRuntime.productClock_strict_exponent q R p hq hRank hGap
  let ω := max ωL (max ωM ωP)
  have hLeL : ωL ≤ ω := le_max_left _ _
  have hLeM : ωM ≤ ω := (le_max_left _ _).trans (le_max_right _ _)
  have hLeP : ωP ≤ ω := (le_max_right _ _).trans (le_max_right _ _)
  have hTwo : 2 < ω := hTwoL.trans_le hLeL
  have hBelow : ω < p := max_lt hPL (max_lt hPM hPP)
  refine ⟨ω,hTwo,hBelow,CL+2*CM+CP+128,by positivity,?_⟩
  intro d hWidth
  have hL0 := hLive (liveData d) hWidth
  have hU0 := hMaterialize (upperData d) hWidth
  have hQ0 := hMaterialize (lowerData d) hWidth
  have hP0 := hProduct (correctionData d) hWidth
  change (NLALiveSchurUpdateProgram.liveClock q R (liveData d):ℝ) ≤ CL*sizeWeight d.n d.w ωL at hL0
  change (NLAThinNodeMaterializeProgram.materializeClock q R (upperData d):ℝ) ≤ CM*sizeWeight d.n d.w ωM at hU0
  change (NLAThinNodeMaterializeProgram.materializeClock q R (lowerData d):ℝ) ≤ CM*sizeWeight d.n d.w ωM at hQ0
  change (NLAStoredStructuredProductProgram.productClock q R (correctionData d):ℝ) ≤ CP*sizeWeight d.n d.w ωP at hP0
  have hL := hL0.trans (mul_le_mul_of_nonneg_left (sizeWeight_mono d.n d.w ωL ω hLeL) hCL.le)
  have hU := hU0.trans (mul_le_mul_of_nonneg_left (sizeWeight_mono d.n d.w ωM ω hLeM) hCM.le)
  have hQ := hQ0.trans (mul_le_mul_of_nonneg_left (sizeWeight_mono d.n d.w ωM ω hLeM) hCM.le)
  have hP := hP0.trans (mul_le_mul_of_nonneg_left (sizeWeight_mono d.n d.w ωP ω hLeP) hCP.le)
  have hV : (1:ℝ) ≤ ((max 1 d.n:ℕ):ℝ) := by exact_mod_cast le_max_left 1 d.n
  have hV2 : (1:ℝ) ≤ ((max 1 d.n:ℕ):ℝ)^2 := by nlinarith
  have hNSquare : (d.n:ℝ)^2 ≤ ((max 1 d.n:ℕ):ℝ)^2 := by
    have h := Nat.mul_self_le_mul_self (le_max_right 1 d.n)
    simpa only [pow_two] using (by exact_mod_cast h :
      (d.n:ℝ)*(d.n:ℝ) ≤ ((max 1 d.n:ℕ):ℝ)*((max 1 d.n:ℕ):ℝ))
  have hPower := Real.one_le_rpow
    (by exact_mod_cast le_max_left 1 d.w : (1:ℝ) ≤ ((max 1 d.w:ℕ):ℝ)) (by linarith : 0 ≤ ω-2)
  have hArea : ((max 1 d.n:ℕ):ℝ)^2 ≤ sizeWeight d.n d.w ω := by
    dsimp only [sizeWeight]
    nlinarith only [mul_le_mul_of_nonneg_left hPower (sq_nonneg ((max 1 d.n:ℕ):ℝ))]
  dsimp only [schurClock]
  have hLength : allocationArguments.length = 27 := rfl
  rw [hLength]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [hL,hU,hQ,hP,hV2,hNSquare,hArea]

end NLAStructuredInverseSchurRuntime
