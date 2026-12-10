module

public import SpectralRegularisation.Implementation.RootRecursionGlobalWordsWork
public import SpectralRegularisation.Implementation.RootLargeUniformClockWork
public import SpectralRegularisation.Implementation.RootDerivativePreparationUniformClockWork
public import SpectralRegularisation.Implementation.RootRecursiveCertifiedLargePathWork

@[expose] public section

/-! Uniform local costs for the unchanged root controller. One absolute
coefficient and one invocation-wide scale are used at every descendant.
The saved-word and allocation premises below are the concrete checked local
posts; the enclosing degree induction must derive them from its executions.
No global recursive execution theorem is asserted by these local bounds. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursionLocalBudget
open NLARootRecursionGlobalWords NLARootRecursionConcreteAllocation
  NLARootRecursionGlobalProfile NLARootRecursionPrecisionEnvelope
  NLARootQueryUniformClock NLARootRecursionPositiveMass
  NLARootStableResult NLARootPrecisionProgram

def localCoefficient : ℝ := 1000000*(smallCoefficient+
  NLABalancedRecoveryUniformClock.clockConstant+normalizationCoefficient+
  NLARootLargeUniformClock.outerCoefficient+10000)

def budget (n bits arena : ℕ) : ℝ := localCoefficient*(globalScale n bits arena:ℝ)^4

theorem coefficient_bounds : 0<smallCoefficient ∧ 0<normalizationCoefficient ∧
    0<NLABalancedRecoveryUniformClock.clockConstant ∧
    0<NLARootLargeUniformClock.outerCoefficient := by
  have hq:=query_coefficient_positive
  have hp:=preparation_coefficient_positive
  refine ⟨?_,?_,NLABalancedRecoveryUniformClock.constant_positive,
    NLARootLargeUniformClock.outer_coefficient_positive⟩
  · dsimp only [smallCoefficient];linarith
  · dsimp only [normalizationCoefficient];linarith

theorem coefficient_positive : 0<localCoefficient := by
  have h:=coefficient_bounds
  dsimp only [localCoefficient]
  linarith only [h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem budget_positive (n bits arena : ℕ) : 0<budget n bits arena := by
  have h:=coefficient_positive
  have hs : (0:ℝ)<(globalScale n bits arena:ℝ) := by
    exact_mod_cast (show 0<globalScale n bits arena by have h:=global_scale_positive n bits arena;omega)
  dsimp only [budget]
  positivity

theorem quartic_powers (S : ℕ) (hS : 1≤S) :
    (1:ℝ)≤(S:ℝ)^4 ∧ (S:ℝ)≤(S:ℝ)^4 ∧
    (S:ℝ)^2≤(S:ℝ)^4 ∧ (S:ℝ)^3≤(S:ℝ)^4 := by
  have h0:=Nat.pow_le_pow_right hS (show 0≤4 by omega)
  have h1:=Nat.pow_le_pow_right hS (show 1≤4 by omega)
  have h2:=Nat.pow_le_pow_right hS (show 2≤4 by omega)
  have h3:=Nat.pow_le_pow_right hS (show 3≤4 by omega)
  constructor
  · exact_mod_cast h0
  constructor
  · simpa only [pow_one] using (show (S:ℝ)^1≤(S:ℝ)^4 by exact_mod_cast h1)
  exact ⟨by exact_mod_cast h2,by exact_mod_cast h3⟩

theorem quartic_units (m S : ℕ) (hS : 1≤S) :
    work m≤work m*(S:ℝ)^4 ∧ (S:ℝ)≤work m*(S:ℝ)^4 ∧ 1≤work m*(S:ℝ)^4 := by
  have hp:=quartic_powers S hS
  have hw:=work_one m
  have hw0 : 0≤work m := le_trans (by norm_num : (0:ℝ)≤1) hw
  have h1:=mul_le_mul_of_nonneg_left hp.1 hw0
  have h2:=mul_le_mul_of_nonneg_right hw (show 0≤(S:ℝ)^4 by positivity)
  simp only [mul_one,one_mul] at h1 h2
  exact ⟨h1,hp.2.1.trans h2,hp.1.trans h2⟩

theorem work_small (m : ℕ) (hm : m≤200) : work m≤40401 := by
  have hx : (1:ℝ)≤((m+1:ℕ):ℝ) := by exact_mod_cast (show 1≤m+1 by omega)
  have hb : ((m+1:ℕ):ℝ)≤201 := by exact_mod_cast (show m+1≤201 by omega)
  have h:=Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (3/2:ℝ)≤2)
  norm_num at h
  dsimp only [work]
  simp only [Nat.cast_add,Nat.cast_one] at hx hb ⊢
  nlinarith only [h,hb,hx]

theorem mass_work (m : ℕ) : NLABalancedRecoveryClockGeometry.mass m≤work m := by
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ m) (by norm_num)

theorem profile_scales
    (n rootBits initialArena m bits source arena top phase : ℕ)
    (h : profile n rootBits initialArena (growth n rootBits) m bits source arena top phase) :
    scale m (precisionB m (effectiveRequest m bits))≤globalScale n rootBits initialArena ∧
    NLABalancedRecoveryClockGeometry.logSize m (effectiveRequest m bits)≤globalScale n rootBits initialArena := by
  have hm:=h.1
  have hb:=effective_precision_cap n rootBits initialArena (growth n rootBits) m bits source arena top phase h
  have hB:=factor_precision_cap n rootBits initialArena (growth n rootBits) m bits source arena top phase h
  have hn:=Nat.clog_mono_right 2 (Nat.add_le_add_right hm 3)
  have hq:=Nat.clog_mono_right 2
    (show precisionB m (effectiveRequest m bits)+9≤precisionCap n rootBits+9 by omega)
  have hSize : m+effectiveRequest m bits+2≤(n+3)*(precisionCap n rootBits+9) := by
    nlinarith only [hm,hb,Nat.zero_le (n*precisionCap n rootBits)]
  have hr:=Nat.clog_mono_right 2 hSize
  have hp:=clog_product (n+3) (precisionCap n rootBits+9)
  dsimp only [scale,globalScale,NLABalancedRecoveryClockGeometry.logSize,
    NLABalancedRecoveryClockGeometry.inputSize]
  constructor <;> omega

theorem recovery_bound
    (n rootBits initialArena m bits source arena top phase : ℕ)
    (h : profile n rootBits initialArena (growth n rootBits) m bits source arena top phase) :
    NLABalancedRecoveryUniformClock.bound m (effectiveRequest m bits)≤
      NLABalancedRecoveryUniformClock.clockConstant*work m*(globalScale n rootBits initialArena:ℝ)^4 := by
  have hs : 1≤globalScale n rootBits initialArena := by have h:=global_scale_positive n rootBits initialArena;omega
  have hLog : (NLABalancedRecoveryClockGeometry.logSize m (effectiveRequest m bits):ℝ)≤
      (globalScale n rootBits initialArena:ℝ) := by exact_mod_cast (profile_scales n rootBits initialArena m bits source arena top phase h).2
  have hPow : (NLABalancedRecoveryClockGeometry.logSize m (effectiveRequest m bits):ℝ)^3≤
      (globalScale n rootBits initialArena:ℝ)^4 := by
    exact (pow_le_pow_left₀ (by positivity) hLog 3).trans (quartic_powers _ hs).2.2.2
  have hc:=NLABalancedRecoveryUniformClock.constant_positive
  have hMul:=mul_le_mul (mass_work m) hPow (by positivity)
    (show 0≤work m by have hw:=work_one m;linarith)
  have hFinal:=mul_le_mul_of_nonneg_left hMul hc.le
  dsimp only [NLABalancedRecoveryUniformClock.bound]
  nlinarith only [hFinal]

theorem small_recovery_bound
    (n rootBits initialArena m bits source arena top phase : ℕ)
    (h : profile n rootBits initialArena (growth n rootBits) m bits source arena top phase) :
    NLARootSmallRecovery.recoveryClock m (effectiveRequest m bits)+1≤
      (smallCoefficient+NLABalancedRecoveryUniformClock.clockConstant+2)*work m*
        (globalScale n rootBits initialArena:ℝ)^4 := by
  have hs : 1≤globalScale n rootBits initialArena := by have h:=global_scale_positive n rootBits initialArena;omega
  have hQ:=small_entry_clock m (effectiveRequest m bits)
  have hScale : (scale m (precisionB m (effectiveRequest m bits)):ℝ)≤
      (globalScale n rootBits initialArena:ℝ) := by exact_mod_cast (profile_scales n rootBits initialArena m bits source arena top phase h).1
  have hPow : (scale m (precisionB m (effectiveRequest m bits)):ℝ)^2≤
      (globalScale n rootBits initialArena:ℝ)^4 :=
    (pow_le_pow_left₀ (by positivity) hScale 2).trans (quartic_powers _ hs).2.2.1
  have hGrow:=mul_le_mul_of_nonneg_left hPow
    (show 0≤smallCoefficient*work m by have hc:=coefficient_bounds.1;have hw:=work_one m;positivity)
  have hR:=recovery_bound n rootBits initialArena m bits source arena top phase h
  have hOne:=(quartic_units m _ hs).2.2
  dsimp only [NLARootSmallRecovery.recoveryClock]
  nlinarith only [hQ,hGrow,hR,hOne]

theorem factor_bound
    (n rootBits initialArena m bits source arena top phase k frame Fo Go tag : ℕ)
    (h : profile n rootBits initialArena (growth n rootBits) m bits source arena top phase)
    (hm : 2≤m) (hk : k≤m) (hSource : source≤arena)
    (hWork : arena+2*m≤frame) (hFo : Fo≤frame) (hGo : Go≤frame) (hTag : tag≤3)
    (hAllocation : NLARootFactorNormalization.childArena 4 m k frame+1≤growth n rootBits*(arena+1)) :
    (NLARootRecursiveCertifiedFactorBody.factorOverhead m bits k source arena (arena+2*m)
      top phase Fo Go tag frame:ℝ)≤(normalizationCoefficient+1060)*work m*
        (globalScale n rootBits initialArena:ℝ)^4 := by
  have hNat:=factor_overhead n rootBits initialArena m bits source arena top phase k frame Fo Go tag
    h hm hk hSource hWork hFo hGo hTag hAllocation
  have hRaw : (NLARootRecursiveCertifiedFactorBody.factorOverhead m bits k source arena (arena+2*m)
      top phase Fo Go tag frame:ℝ)≤(NLARootFactorNormalization.clock 4 m k:ℝ)+
        352*(Nat.clog 2 (wordCap n rootBits initialArena+1):ℝ)+23*(k:ℝ)+23*(m:ℝ)+662 := by exact_mod_cast hNat
  have hs : 1≤globalScale n rootBits initialArena := by have h:=global_scale_positive n rootBits initialArena;omega
  have hUnits:=quartic_units m (globalScale n rootBits initialArena) hs
  have hLog : (Nat.clog 2 (wordCap n rootBits initialArena+1):ℝ)≤(globalScale n rootBits initialArena:ℝ) := by
    exact_mod_cast (show Nat.clog 2 (wordCap n rootBits initialArena+1)≤globalScale n rootBits initialArena by dsimp only [globalScale];omega)
  have hNorm:=normalization_clock m k hk
  have hNormGrow:=mul_le_mul_of_nonneg_left hUnits.1 coefficient_bounds.2.1.le
  have hM : (m:ℝ)≤work m := by
    have h:=work_linear m
    have hNat : (m:ℝ)≤((m+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ m
    exact hNat.trans h
  have hK : (k:ℝ)≤work m := le_trans (by exact_mod_cast hk) hM
  nlinarith only [hRaw,hLog,hNorm,hNormGrow,hM,hK,hUnits.1,hUnits.2.1,hUnits.2.2]

theorem large_prefix_bound
    (n rootBits initialArena m bits source arena top phase : ℕ)
    (h : profile n rootBits initialArena (growth n rootBits) m bits source arena top phase)
    (hm : 200<m) (hSource : source≤arena) :
    NLARootRecursiveCertifiedLargePath.largeOverheadBound m (effectiveRequest m bits)
      source (arena+2*m) top phase≤
      (NLARootLargeUniformClock.outerCoefficient+NLABalancedRecoveryUniformClock.clockConstant+863)*
        work m*(globalScale n rootBits initialArena:ℝ)^4 := by
  have hs : 1≤globalScale n rootBits initialArena := by have h:=global_scale_positive n rootBits initialArena;omega
  have hUnits:=quartic_units m (globalScale n rootBits initialArena) hs
  have hScale : (scale m (precisionB m (effectiveRequest m bits)):ℝ)≤
      (globalScale n rootBits initialArena:ℝ) := by exact_mod_cast (profile_scales n rootBits initialArena m bits source arena top phase h).1
  have hP2 : (scale m (precisionB m (effectiveRequest m bits)):ℝ)^2≤
      (globalScale n rootBits initialArena:ℝ)^4 :=
    (pow_le_pow_left₀ (by positivity) hScale 2).trans (quartic_powers _ hs).2.2.1
  have hP4 : (scale m (precisionB m (effectiveRequest m bits)):ℝ)^4≤
      (globalScale n rootBits initialArena:ℝ)^4 := pow_le_pow_left₀ (by positivity) hScale 4
  have hPrep:=NLARootDerivativePreparationUniformClock.preparation_clock m (effectiveRequest m bits)
  have hPrepGrow:=mul_le_mul_of_nonneg_left hP2
    (show 0≤400*work m by have h:=work_one m;positivity)
  have hd : NLARootSplitNumerics.derivativeDegree m≤m := by
    have h:=NLARootSplitNumerics.derivative_degree_bounds m hm;omega
  have hOuter:=NLARootLargeUniformClock.outer_clock m (precisionB m (effectiveRequest m bits))
    (NLARootSplitNumerics.derivativeDegree m) hd
  have hOuterGrow:=mul_le_mul_of_nonneg_left hP4
    (show 0≤NLARootLargeUniformClock.outerCoefficient*work m by
      have h:=coefficient_bounds.2.2.2;have hw:=work_one m;positivity)
  have hReturn:=derivative_return_clock n rootBits initialArena m bits source arena top phase h hm hSource
  have hReturnR : (NLARootDerivativeReturnExecution.returnClock
      (NLARootRecursiveFrames.savedWords m (effectiveRequest m bits) source (arena+2*m) top phase
        (precisionB m (effectiveRequest m bits)) (NLARootSplitNumerics.derivativeDegree m)
        (NLAHighDerivativeSetup.outputBase m (arena+2*m))
        (NLAHighDerivativeSetup.workspaceEnd m (arena+2*m))
        (childExponent m (NLARootSplitNumerics.derivativeDegree m) (NLARootSplitNumerics.dilation m)
          (effectiveRequest m bits))):ℝ)≤176*(Nat.clog 2 (wordCap n rootBits initialArena+1):ℝ)+237 := by
    exact_mod_cast hReturn
  have hWordLog : (Nat.clog 2 (wordCap n rootBits initialArena+1):ℝ)≤(globalScale n rootBits initialArena:ℝ) := by
    exact_mod_cast (show Nat.clog 2 (wordCap n rootBits initialArena+1)≤globalScale n rootBits initialArena by dsimp only [globalScale];omega)
  have hBLog : (Nat.clog 2 (precisionB m (effectiveRequest m bits)+9):ℝ)≤(globalScale n rootBits initialArena:ℝ) :=
    (show (Nat.clog 2 (precisionB m (effectiveRequest m bits)+9):ℝ)≤
      (scale m (precisionB m (effectiveRequest m bits)):ℝ) by exact_mod_cast (NLARootQueryUniformClock.precision_clog _ _).2).trans hScale
  have hR:=recovery_bound n rootBits initialArena m bits source arena top phase h
  dsimp only [NLARootRecursiveCertifiedLargePath.largeOverheadBound,NLARootLargeRecoveryHandoff.recoveryClock]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [hPrep,hPrepGrow,hOuter,hOuterGrow,hReturnR,hWordLog,hBLog,hR,hUnits.2.1,hUnits.2.2]

theorem coefficient_small :
    40401*(smallCoefficient+NLABalancedRecoveryUniformClock.clockConstant+normalizationCoefficient+1077)≤localCoefficient := by
  have h:=coefficient_bounds
  dsimp only [localCoefficient]
  nlinarith only [h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem coefficient_large :
    4*(NLARootLargeUniformClock.outerCoefficient+NLABalancedRecoveryUniformClock.clockConstant+normalizationCoefficient+1938)≤localCoefficient := by
  have h:=coefficient_bounds
  dsimp only [localCoefficient]
  nlinarith only [h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem base_bound (n bits arena : ℕ) : (26:ℝ)≤budget n bits arena := by
  have hC : (26:ℝ)≤localCoefficient := by
    have h:=coefficient_bounds
    dsimp only [localCoefficient]
    linarith only [h.1,h.2.1,h.2.2.1,h.2.2.2]
  have hs : 1≤globalScale n bits arena := by have h:=global_scale_positive n bits arena;omega
  have hGrow:=mul_le_mul_of_nonneg_left (quartic_powers _ hs).1 coefficient_positive.le
  dsimp only [budget]
  nlinarith only [hC,hGrow]

theorem small_parent_bound
    (n rootBits initialArena m bits source arena top phase k frame Fo Go tag : ℕ)
    (h : profile n rootBits initialArena (growth n rootBits) m bits source arena top phase)
    (hm : 2≤m) (hSmall : m≤200) (hk : k≤m) (hSource : source≤arena)
    (hWork : arena+2*m≤frame) (hFo : Fo≤frame) (hGo : Go≤frame) (hTag : tag≤3)
    (hFrame : frame≤NLARootSmallRecovery.factorArena m (effectiveRequest m bits) (arena+2*m)+4000000*(m+1)^3) :
    15+(NLARootSmallRecovery.recoveryClock m (effectiveRequest m bits)+1)+
      (NLARootRecursiveCertifiedFactorBody.factorOverhead m bits k source arena (arena+2*m)
        top phase Fo Go tag frame:ℝ)≤budget n rootBits initialArena := by
  have hAlloc:=small_child_allocation n rootBits initialArena (growth n rootBits) m bits source arena top phase k frame h hk hFrame
  have hQ:=small_recovery_bound n rootBits initialArena m bits source arena top phase h
  have hF:=factor_bound n rootBits initialArena m bits source arena top phase k frame Fo Go tag
    h hm hk hSource hWork hFo hGo hTag hAlloc
  have hs : 1≤globalScale n rootBits initialArena := by have h:=global_scale_positive n rootBits initialArena;omega
  have hOne:=(quartic_units m _ hs).2.2
  have hc : 0≤smallCoefficient+NLABalancedRecoveryUniformClock.clockConstant+normalizationCoefficient+1077 := by
    have h:=coefficient_bounds
    linarith only [h.1,h.2.1,h.2.2.1]
  have hWorkSmall:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (work_small m hSmall) hc)
    (show 0≤(globalScale n rootBits initialArena:ℝ)^4 by positivity)
  have hCGrow:=mul_le_mul_of_nonneg_right coefficient_small
    (show 0≤(globalScale n rootBits initialArena:ℝ)^4 by positivity)
  dsimp only [budget]
  nlinarith only [hQ,hF,hOne,hWorkSmall,hCGrow]

theorem large_parent_bound
    (n rootBits initialArena m bits source arena top phase k frame Fo Go tag queryArena : ℕ)
    (h : profile n rootBits initialArena (growth n rootBits) m bits source arena top phase)
    (hm : 200<m) (hk : k≤m) (hSource : source≤arena)
    (hWork : arena+2*m≤frame) (hFo : Fo≤frame) (hGo : Go≤frame) (hTag : tag≤3)
    (hQuery : queryArena≤arena+32*(m+1)^2)
    (hFrame : frame≤NLARootLargeRecoveryHandoff.factorArena m (effectiveRequest m bits) queryArena+4000000*(m+1)^3) :
    15+NLARootRecursiveCertifiedLargePath.largeOverheadBound m (effectiveRequest m bits)
      source (arena+2*m) top phase+
      (NLARootRecursiveCertifiedFactorBody.factorOverhead m bits k source arena (arena+2*m)
        top phase Fo Go tag frame:ℝ)≤budget n rootBits initialArena*weight m := by
  have hAlloc:=large_child_allocation n rootBits initialArena (growth n rootBits) m bits source arena top phase
    k frame queryArena h hk hQuery hFrame
  have hQ:=large_prefix_bound n rootBits initialArena m bits source arena top phase h hm hSource
  have hF:=factor_bound n rootBits initialArena m bits source arena top phase k frame Fo Go tag
    h (by omega) hk hSource hWork hFo hGo hTag hAlloc
  have hs : 1≤globalScale n rootBits initialArena := by have h:=global_scale_positive n rootBits initialArena;omega
  have hOne:=(quartic_units m _ hs).2.2
  have hc : 0≤NLARootLargeUniformClock.outerCoefficient+NLABalancedRecoveryUniformClock.clockConstant+normalizationCoefficient+1938 := by
    have h:=coefficient_bounds
    linarith only [h.2.1,h.2.2.1,h.2.2.2]
  have hWorkWeight:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (NLARootLargeUniformClock.work_le_weight m) hc)
    (show 0≤(globalScale n rootBits initialArena:ℝ)^4 by positivity)
  have hCGrow:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right coefficient_large (weight_nonneg m))
    (show 0≤(globalScale n rootBits initialArena:ℝ)^4 by positivity)
  dsimp only [budget]
  nlinarith only [hQ,hF,hOne,hWorkWeight,hCGrow]

end NLARootRecursionLocalBudget
end
