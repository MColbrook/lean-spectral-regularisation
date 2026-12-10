module

public import SpectralRegularisation.Implementation.ReadOnlyRadiiRuntimeWork
public import SpectralRegularisation.Implementation.RootRecursionPrecisionEnvelopeWork
public import SpectralRegularisation.Implementation.LargeAnnulusQueryCallWork
public import SpectralRegularisation.Implementation.RootRecoveryEntryWork
public import SpectralRegularisation.Implementation.RootFactorNormalizationProgramWork

@[expose] public section

/-! Uniform bounds for the actual fixed-radix4 query and normalization clocks.
All real powers/logarithmic scales are proof bounds, never RAM instructions.
The three existing radius/Taylor runtime sources are reused with attribution
and freshly checked in the pinned context. Whole recursive time is separate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootQueryUniformClock

def scale (m B : ℕ) : ℕ := Nat.clog 2 (m+3)+Nat.clog 2 (B+9)+10
def work (m : ℕ) : ℝ := ((m+1:ℕ):ℝ)^(3/2:ℝ)
def queryCoefficient : ℝ := NLAReadOnlyRadiiRuntime.queryConstant 2+2000
def smallCoefficient : ℝ := 3*queryCoefficient+200
def preparationCoefficient : ℝ := NLATaylorTranslationRuntime.translationConstant 2+129
def normalizationCoefficient : ℝ := 2*preparationCoefficient+200

theorem scale_ten (m B : ℕ) : 10≤scale m B := by dsimp only [scale];omega

theorem old_log_scale (m B : ℕ) : NLATranslatedRadiiRuntime.logSize m B≤scale m B := by
  have hm:=Nat.clog_mono_right 2 (show m+2≤m+3 by omega)
  have hb:=Nat.clog_mono_right 2 (show B+2≤B+9 by omega)
  dsimp only [NLATranslatedRadiiRuntime.logSize,scale]
  omega

theorem count_clog (m B n : ℕ) (hn : n≤m) : Nat.clog 2 n≤scale m B := by
  have h:=Nat.clog_mono_right 2 (show n≤m+3 by omega)
  dsimp only [scale]
  omega

theorem precision_clog (m B : ℕ) : Nat.clog 2 (B+4)≤scale m B ∧ Nat.clog 2 (B+9)≤scale m B := by
  have h:=Nat.clog_mono_right 2 (show B+4≤B+9 by omega)
  dsimp only [scale]
  omega

theorem chain_depth_clog (m B : ℕ) : Nat.clog 2 (100*(m+3))≤scale m B := by
  have h:=NLARootRecursionPrecisionEnvelope.clog_product 100 (m+3)
  have h100 : Nat.clog 2 100≤7 := Nat.clog_le_of_le_pow (by norm_num)
  dsimp only [scale]
  omega

theorem work_linear (m : ℕ) : ((m+1:ℕ):ℝ)≤work m := by
  have hx : (1:ℝ)≤((m+1:ℕ):ℝ) := by exact_mod_cast (show 1≤m+1 by omega)
  simpa only [work,Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)≤3/2)

theorem work_one (m : ℕ) : 1≤work m := by
  have hx : (1:ℝ)≤((m+1:ℕ):ℝ) := by exact_mod_cast (show 1≤m+1 by omega)
  exact hx.trans (work_linear m)

theorem work_scale (m B : ℕ) :
    ((m+1:ℕ):ℝ)≤work m*(scale m B:ℝ)^2 ∧
    (scale m B:ℝ)≤work m*(scale m B:ℝ)^2 ∧ 1≤work m*(scale m B:ℝ)^2 := by
  have hv:=work_linear m
  have hv1:=work_one m
  have hs : (1:ℝ)≤(scale m B:ℝ) := by exact_mod_cast (show 1≤scale m B by have h:=scale_ten m B;omega)
  have hs2 : (1:ℝ)≤(scale m B:ℝ)^2 := by nlinarith
  have hv0 : 0≤work m := le_trans (by norm_num : (0:ℝ)≤1) hv1
  have hGrow : work m≤work m*(scale m B:ℝ)^2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs2 hv0
  have hScale : (scale m B:ℝ)≤work m*(scale m B:ℝ)^2 := by
    have h:=mul_le_mul_of_nonneg_right hv1 (sq_nonneg (scale m B:ℝ))
    nlinarith only [h,hs]
  exact ⟨hv.trans hGrow,hScale,hv1.trans hGrow⟩

theorem query_coefficient_positive : 0<queryCoefficient := by
  have h:=NLAReadOnlyRadiiRuntime.queryConstant_positive 2
  dsimp only [queryCoefficient]
  linarith

theorem radii_clock (m B : ℕ) :
    (NLAReadOnlyRadiiSetup.clock 4 m B:ℝ)≤
      NLAReadOnlyRadiiRuntime.queryConstant 2*work m*(scale m B:ℝ)^2 := by
  have hRaw:=NLAReadOnlyRadiiRuntime.clock_le_real_power 2 m B (by decide)
  have h : (NLAReadOnlyRadiiSetup.clock 4 m B:ℝ)≤NLAReadOnlyRadiiRuntime.queryConstant 2*
      work m*(NLATranslatedRadiiRuntime.logSize m B:ℝ)^2 := by
    convert hRaw using 1 <;> norm_num [work]
  have hc:=NLAReadOnlyRadiiRuntime.queryConstant_positive 2
  have hLog : (NLATranslatedRadiiRuntime.logSize m B:ℝ)≤(scale m B:ℝ) := by
    exact_mod_cast old_log_scale m B
  have hw0 : 0≤work m := le_trans (by norm_num : (0:ℝ)≤1) (work_one m)
  have hCoeff : 0≤NLAReadOnlyRadiiRuntime.queryConstant 2*work m := mul_nonneg hc.le hw0
  have hPow : (NLATranslatedRadiiRuntime.logSize m B:ℝ)^2≤(scale m B:ℝ)^2 := by gcongr
  exact h.trans (mul_le_mul_of_nonneg_left hPow hCoeff)

theorem large_query_clock (m B : ℕ) :
    (NLALargeAnnulusQueryCall.queryClock 4 m B:ℝ)≤queryCoefficient*work m*(scale m B:ℝ)^2 := by
  have hr:=radii_clock m B
  have hb:=work_scale m B
  have hc : (Nat.clog 2 (B+4):ℝ)≤(scale m B:ℝ) := by exact_mod_cast (precision_clog m B).1
  have ht : NLAAnnulusTargetCounts.targetUpper m≤m := Nat.sub_le _ _
  have hg : ((NLAAnnulusTargetCounts.targetUpper m+1-NLAAnnulusTargetCounts.targetLower m:ℕ):ℝ)≤((m+1:ℕ):ℝ) := by
    exact_mod_cast (show NLAAnnulusTargetCounts.targetUpper m+1-NLAAnnulusTargetCounts.targetLower m≤m+1 by omega)
  have hm : (m:ℝ)≤((m+1:ℕ):ℝ) := by exact_mod_cast (Nat.le_succ m)
  dsimp only [NLALargeAnnulusQueryCall.queryClock,queryCoefficient]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [hr,hc,hg,hm,hb.1,hb.2.1,hb.2.2]

theorem small_query_clock (m B : ℕ) :
    (NLASmallAnnulusCountNormalizedQueryCall.queryClock 4 m B:ℝ)≤queryCoefficient*work m*(scale m B:ℝ)^2 := by
  have hr:=radii_clock m B
  have hb:=work_scale m B
  have hc : (Nat.clog 2 (B+4):ℝ)≤(scale m B:ℝ) := by exact_mod_cast (precision_clog m B).1
  have hg : ((m-1:ℕ):ℝ)≤((m+1:ℕ):ℝ) := by exact_mod_cast (show m-1≤m+1 by omega)
  have hm : (m:ℝ)≤((m+1:ℕ):ℝ) := by exact_mod_cast (Nat.le_succ m)
  dsimp only [NLASmallAnnulusCountNormalizedQueryCall.queryClock,queryCoefficient]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [hr,hc,hg,hm,hb.1,hb.2.1,hb.2.2]

theorem small_entry_clock (m bits : ℕ) :
    (NLARootRecoveryEntry.smallClock 4 m bits:ℝ)≤smallCoefficient*work m*
      (scale m (NLARootPrecisionProgram.precisionB m bits):ℝ)^2 := by
  let B:=NLARootPrecisionProgram.precisionB m bits
  have hq:=small_query_clock m B
  have hb:=work_scale m B
  have hc4 : (Nat.clog 2 (B+4):ℝ)≤(scale m B:ℝ) := by exact_mod_cast (precision_clog m B).1
  have hc9 : (Nat.clog 2 (B+9):ℝ)≤(scale m B:ℝ) := by exact_mod_cast (precision_clog m B).2
  dsimp only [NLARootRecoveryEntry.smallClock,NLARootSmallPreparationExecution.preparationClock,
    NLASmallAnnulusCountNormalizedRoot.clock,smallCoefficient]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [hq,hc4,hc9,hb.2.1,hb.2.2]

theorem preparation_coefficient_positive : 0<preparationCoefficient := by
  have h:=NLATaylorTranslationRuntime.translationConstant_positive 2
  dsimp only [preparationCoefficient]
  linarith

theorem normalization_preparation_clock (m : ℕ) :
    (NLARootCirclePreparationExecution.preparationClock 4 m:ℝ)≤preparationCoefficient*work m := by
  have hRaw:=NLATaylorTranslationRuntime.clock_le_real_power 2 m (by decide)
  have h : (NLATaylorTranslationExecution.clock 4 m:ℝ)≤NLATaylorTranslationRuntime.translationConstant 2*work m := by
    convert hRaw using 1 <;> norm_num [work]
  have hLogNat : Nat.clog 2 (m+1)≤m+1 :=
    Nat.clog_le_of_le_pow (NLARootRecursionSize.pow_two_dominates (m+1))
  have hLog : (Nat.clog 2 (m+1):ℝ)≤((m+1:ℕ):ℝ) := by exact_mod_cast hLogNat
  have hw:=work_linear m
  have h1:=work_one m
  simp only [Nat.cast_add,Nat.cast_ofNat] at hLog hw
  dsimp only [NLARootCirclePreparationExecution.preparationClock,preparationCoefficient]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [h,hLog,hw,h1]

theorem normalization_clock (m k : ℕ) (hk : k≤m) :
    (NLARootFactorNormalization.clock 4 m k:ℝ)≤normalizationCoefficient*work m := by
  have hi:=normalization_preparation_clock k
  have ho:=normalization_preparation_clock (m-k)
  have hkWork : work k≤work m := by
    have hBase : ((k+1:ℕ):ℝ)≤((m+1:ℕ):ℝ) := by exact_mod_cast (Nat.add_le_add_right hk 1)
    exact Real.rpow_le_rpow (by positivity) hBase (by norm_num)
  have hoWork : work (m-k)≤work m := by
    have hBase : ((m-k+1:ℕ):ℝ)≤((m+1:ℕ):ℝ) := by exact_mod_cast (Nat.add_le_add_right (Nat.sub_le m k) 1)
    exact Real.rpow_le_rpow (by positivity) hBase (by norm_num)
  have hp:=preparation_coefficient_positive
  have hi':=hi.trans (mul_le_mul_of_nonneg_left hkWork hp.le)
  have ho':=ho.trans (mul_le_mul_of_nonneg_left hoWork hp.le)
  have h1:=work_one m
  dsimp only [NLARootFactorNormalization.clock,normalizationCoefficient]
  simp only [Nat.cast_add,Nat.cast_ofNat]
  nlinarith only [hi',ho',h1]

end NLARootQueryUniformClock
end
