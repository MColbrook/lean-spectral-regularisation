module

public import SpectralRegularisation.Implementation.RootRecursiveCertifiedContractWork
public import SpectralRegularisation.Implementation.RootRecursionAddressEnvelopeWork

@[expose] public section

/-! Proof-only invariant for one original fixed-root invocation. Precision
and addresses are capped by the remaining logarithmic degree rank. The step
lemmas require actual degree shrinkage and actual allocation bounds; those
obligations cannot be replaced by this definition. No profile, cap or rank is
a machine input. The whole root clock still needs a shared local-work bound.
Attributed reuse: checked degree-rank, precision and affine-envelope lemmas. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursionGlobalProfile
open NLARootRecursiveCertifiedContract NLARootRecursionSize
  NLARootRecursionPrecisionEnvelope NLARootRecursionAddressEnvelope
  NLARootStableResult NLARootPrecisionProgram

def callLevel (n m : ℕ) : ℕ := depthRank n-depthRank m

def profile (n rootBits initialArena growth : ℕ) : CallProfile :=
  fun m bits _source arena top phase =>
    m≤n ∧ effectiveRequest m bits+1≤requestCap n rootBits (callLevel n m) ∧
    arena+1≤arenaCap 1 growth initialArena 0 (callLevel n m) ∧ top≤arena ∧ phase≤3

theorem rank_mono (m n : ℕ) (hm : m≤n) : depthRank m≤depthRank n := by
  have hc:=Nat.clog_mono_right 2 (Nat.pow_le_pow_left hm 50)
  have hMin : min m 200≤min n 200 := min_le_min hm le_rfl
  dsimp only [depthRank]
  omega

theorem level_step (n m d : ℕ) (hm : m≤n) (hd : depthRank d<depthRank m) :
    callLevel n m+1≤callLevel n d := by
  have h:=rank_mono m n hm
  dsimp only [callLevel]
  omega

theorem request_cap_mono (n bits i j : ℕ) (hij : i≤j) :
    requestCap n bits i≤requestCap n bits j := by
  have hBase : 1≤precisionMultiplier n := Nat.succ_le_of_lt (multiplier_pos n)
  dsimp only [requestCap]
  gcongr

theorem initial_profile (n bits source arena growth top phase : ℕ)
    (hTop : top≤arena) (hPhase : phase≤3) :
    profile n bits arena growth n bits source arena top phase := by
  refine ⟨le_rfl,?_,?_,hTop,hPhase⟩
  · change max bits (n+1)+1≤requestCap n bits (callLevel n n)
    simpa only [callLevel,Nat.sub_self] using NLARootRecursionPrecisionEnvelope.initial_cap n bits
  · simp only [callLevel,Nat.sub_self]
    rw [NLARootRecursionAddressEnvelope.initial_cap]

theorem child_profile
    (n rootBits initialArena growth m bits source arena top phase d childBits childSource childArena childTop childPhase : ℕ)
    (hParent : profile n rootBits initialArena growth m bits source arena top phase)
    (hGrowth : 1≤growth) (hd : d<m) (hLarge : 200<m → 50*d≤49*m)
    (hPrecision : effectiveRequest d childBits+1≤precisionMultiplier n*(effectiveRequest m bits+1))
    (hAllocation : childArena+1≤growth*(arena+1))
    (hTop : childTop≤childArena) (hPhase : childPhase≤3) :
    profile n rootBits initialArena growth d childBits childSource childArena childTop childPhase := by
  have hLevel:=level_step n m d hParent.1 (rank_decreases m d hd hLarge)
  have hPrecisionNext:=NLARootRecursionPrecisionEnvelope.step_cap n rootBits (callLevel n m)
    (effectiveRequest m bits) (effectiveRequest d childBits) hParent.2.1 hPrecision
  have hAddressNext:=NLARootRecursionAddressEnvelope.step_cap 1 growth initialArena 0
    (callLevel n m) arena childArena (by decide) hParent.2.2.1
    (by simpa only [Nat.zero_mul,pow_zero,Nat.mul_one] using hAllocation)
  exact ⟨hd.le.trans hParent.1,
    hPrecisionNext.trans (request_cap_mono n rootBits (callLevel n m+1) (callLevel n d) hLevel),
    hAddressNext.trans (cap_monotone 1 growth initialArena 0 (callLevel n m+1) (callLevel n d)
      (by decide) hGrowth hLevel),hTop,hPhase⟩

theorem factor_child_profile
    (n rootBits initialArena growth m bits source arena top phase d childSource childArena childTop childPhase : ℕ)
    (hParent : profile n rootBits initialArena growth m bits source arena top phase)
    (hGrowth : 1≤growth) (hd : d<m) (hLarge : 200<m → 50*d≤49*m)
    (hAllocation : childArena+1≤growth*(arena+1))
    (hTop : childTop≤childArena) (hPhase : childPhase≤3) :
    profile n rootBits initialArena growth d (precisionB m (effectiveRequest m bits))
      childSource childArena childTop childPhase := by
  apply child_profile n rootBits initialArena growth m bits source arena top phase d
    (precisionB m (effectiveRequest m bits)) childSource childArena childTop childPhase
    hParent hGrowth hd hLarge ?_ hAllocation hTop hPhase
  change max (precisionB m (effectiveRequest m bits)) (d+1)+1≤_
  rw [factor_floor_eq m d (effectiveRequest m bits) hd.le]
  exact factor_precision_linear n m (effectiveRequest m bits) hParent.1

theorem derivative_child_profile
    (n rootBits initialArena growth m bits source arena top phase : ℕ)
    (hParent : profile n rootBits initialArena growth m bits source arena top phase)
    (hm : 200<m) (hGrowth : 8*n+25≤growth) :
    profile n rootBits initialArena growth (NLARootSplitNumerics.derivativeDegree m)
      (childExponent m (NLARootSplitNumerics.derivativeDegree m) (NLARootSplitNumerics.dilation m)
        (effectiveRequest m bits))
      (NLAHighDerivativeSetup.outputBase m (arena+2*m)) (derivativeArena m arena)
      (derivativeArena m arena) 1 := by
  have hDegree:=NLARootSplitNumerics.derivative_degree_bounds m hm
  have hd : NLARootSplitNumerics.derivativeDegree m<m := by omega
  have hShrink : 50*NLARootSplitNumerics.derivativeDegree m≤49*m := by omega
  have hg : 1≤growth := by omega
  have hAllocation : derivativeArena m arena+1≤growth*(arena+1) := by
    rw [derivative_arena_formula]
    have hM : 8*m+25≤growth := by have h:=hParent.1;omega
    have hA : arena≤growth*arena := by
      simpa only [one_mul] using Nat.mul_le_mul_right arena hg
    nlinarith only [hM,hA]
  apply child_profile n rootBits initialArena growth m bits source arena top phase
    (NLARootSplitNumerics.derivativeDegree m)
    (childExponent m (NLARootSplitNumerics.derivativeDegree m) (NLARootSplitNumerics.dilation m)
      (effectiveRequest m bits))
    (NLAHighDerivativeSetup.outputBase m (arena+2*m)) (derivativeArena m arena)
    (derivativeArena m arena) 1 hParent hg hd (fun _=>hShrink) ?_ hAllocation le_rfl (by decide)
  change max (childExponent m (NLARootSplitNumerics.derivativeDegree m) (NLARootSplitNumerics.dilation m)
    (effectiveRequest m bits)) (NLARootSplitNumerics.derivativeDegree m+1)+1≤_
  rw [derivative_floor_eq m (NLARootSplitNumerics.derivativeDegree m) (effectiveRequest m bits)
    hDegree.1 hd.le]
  simpa only [NLARootSplitNumerics.dilation] using
    derivative_precision_linear n m (NLARootSplitNumerics.derivativeDegree m) (effectiveRequest m bits)
      hParent.1 hd.le

theorem precision_clog
    (n rootBits initialArena growth m bits source arena top phase : ℕ)
    (hParent : profile n rootBits initialArena growth m bits source arena top phase) :
    Nat.clog 2 (effectiveRequest m bits+1)≤
      (50*Nat.clog 2 n+201)*(10+2*Nat.clog 2 (n+1))+Nat.clog 2 (rootBits+n+2) := by
  apply request_log_bound n rootBits (callLevel n m) (effectiveRequest m bits)
    (by dsimp only [callLevel];omega) hParent.2.1

theorem address_clog
    (n rootBits initialArena growth m bits source arena top phase : ℕ)
    (hParent : profile n rootBits initialArena growth m bits source arena top phase)
    (hGrowth : 1≤growth) :
    Nat.clog 2 (arena+9)≤Nat.clog 2 (initialArena+1)+depthRank n*Nat.clog 2 growth+4 := by
  have hLevel : callLevel n m≤depthRank n := Nat.sub_le _ _
  have hGlobal:=hParent.2.2.1.trans
    (cap_monotone 1 growth initialArena 0 (callLevel n m) (depthRank n)
      (by decide) hGrowth hLevel)
  have h:=decoded_word_clog 1 growth initialArena 0 (depthRank n) arena hGlobal
  simpa only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero] using h

theorem top_clog
    (n rootBits initialArena growth m bits source arena top phase : ℕ)
    (hParent : profile n rootBits initialArena growth m bits source arena top phase)
    (hGrowth : 1≤growth) :
    Nat.clog 2 (top+9)≤Nat.clog 2 (initialArena+1)+depthRank n*Nat.clog 2 growth+4 := by
  have ht : top+9≤arena+9 := by have h:=hParent.2.2.2.1;omega
  exact (Nat.clog_mono_right 2 ht).trans
    (address_clog n rootBits initialArena growth m bits source arena top phase hParent hGrowth)

end NLARootRecursionGlobalProfile
end
