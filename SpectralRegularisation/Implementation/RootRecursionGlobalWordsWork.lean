module

public import SpectralRegularisation.Implementation.RootRecursionConcreteAllocationWork
public import SpectralRegularisation.Implementation.RootSavedReturnClockWork

@[expose] public section

/-! Every natural value actually saved by the fixed root controller is
bounded from the original invocation's checked profile and allocation step.
The cap is proof-only and includes precision, degree and actual addresses.
No supplied execution time or assumed word-cap oracle occurs in these
lemmas. The whole recursive common-D/time composition remains separate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursionGlobalWords
open NLARootRecursionConcreteAllocation NLARootRecursionGlobalProfile
  NLARootRecursionAddressEnvelope NLARootRecursionPrecisionEnvelope NLARootRecursionSize
  NLARootStableResult NLARootPrecisionProgram NLARootSplitNumerics
  NLARootRecursiveFrames NLARootFactorReturn

def addressCap (n rootBits initialArena : ℕ) : ℕ :=
  arenaCap 1 (growth n rootBits) initialArena 0 (depthRank n)

def wordCap (n rootBits initialArena : ℕ) : ℕ :=
  precisionCap n rootBits+addressCap n rootBits initialArena+n+1000

def globalScale (n rootBits initialArena : ℕ) : ℕ :=
  Nat.clog 2 (n+3)+Nat.clog 2 (precisionCap n rootBits+9)+
    Nat.clog 2 (wordCap n rootBits initialArena+1)+100

theorem global_scale_positive (n rootBits initialArena : ℕ) : 100≤globalScale n rootBits initialArena := by
  dsimp only [globalScale]
  omega

theorem parent_address
    (n rootBits initialArena m bits source arena top phase : ℕ)
    (h : profile n rootBits initialArena (growth n rootBits) m bits source arena top phase) :
    arena≤addressCap n rootBits initialArena := by
  have hLevel : callLevel n m≤depthRank n := Nat.sub_le _ _
  have hA:=h.2.2.1.trans
    (cap_monotone 1 (growth n rootBits) initialArena 0 (callLevel n m) (depthRank n)
      (by decide) (growth_positive n rootBits) hLevel)
  change arena≤arenaCap 1 (growth n rootBits) initialArena 0 (depthRank n)
  omega

theorem next_address
    (n rootBits initialArena m bits source arena top phase child : ℕ)
    (h : profile n rootBits initialArena (growth n rootBits) m bits source arena top phase)
    (hm : 2≤m) (hStep : child+1≤growth n rootBits*(arena+1)) :
    child≤addressCap n rootBits initialArena := by
  have hMin : 1≤min m 200 := le_min (by omega) (by decide)
  have hRank : 1≤depthRank m := by dsimp only [depthRank];omega
  have hRankN:=rank_mono m n h.1
  have hLevel : callLevel n m+1≤depthRank n := by dsimp only [callLevel];omega
  have hNext:=NLARootRecursionAddressEnvelope.step_cap 1 (growth n rootBits) initialArena 0
    (callLevel n m) arena child (by decide) h.2.2.1
    (by simpa only [Nat.zero_mul,pow_zero,Nat.mul_one] using hStep)
  have hA:=hNext.trans
    (cap_monotone 1 (growth n rootBits) initialArena 0 (callLevel n m+1) (depthRank n)
      (by decide) (growth_positive n rootBits) hLevel)
  change child≤arenaCap 1 (growth n rootBits) initialArena 0 (depthRank n)
  omega

theorem normalization_sources (m k frame : ℕ) (hk : k≤m) :
    NLARootFactorNormalization.innerSource frame≤NLARootFactorNormalization.childArena 4 m k frame ∧
    NLARootFactorNormalization.outerSource 4 k frame≤NLARootFactorNormalization.childArena 4 m k frame := by
  refine ⟨child_top m k frame hk,?_⟩
  rw [normalization_arena_formula m k frame hk]
  dsimp only [NLARootFactorNormalization.outerSource,NLARootFactorNormalization.innerSource,
    NLARootCirclePreparationProgram.workspaceEnd]
  norm_num
  omega

theorem factor_words
    (n rootBits initialArena m bits source arena top phase k frame Fo Go tag : ℕ)
    (h : profile n rootBits initialArena (growth n rootBits) m bits source arena top phase)
    (hm : 2≤m) (hk : k≤m) (hSource : source≤arena)
    (hWork : arena+2*m≤frame) (hFo : Fo≤frame) (hGo : Go≤frame) (hTag : tag≤3)
    (hAllocation : NLARootFactorNormalization.childArena 4 m k frame+1≤growth n rootBits*(arena+1)) :
    (∀ q∈returnWords m (effectiveRequest m bits) source (arena+2*m) top phase
      (precisionB m (effectiveRequest m bits)) k
      (NLARootFactorNormalization.innerSource frame) (NLARootFactorNormalization.outerSource 4 k frame)
      0 0 Fo Go tag,q≤wordCap n rootBits initialArena) ∧
    (∀ q∈returnWords m (effectiveRequest m bits) source (arena+2*m) top phase
      (precisionB m (effectiveRequest m bits)) k
      (NLARootFactorNormalization.innerSource frame) (NLARootFactorNormalization.outerSource 4 k frame)
      arena (NLARootFactorNormalization.childArena 4 m k frame) Fo Go tag,q≤wordCap n rootBits initialArena) := by
  have hParentA:=parent_address n rootBits initialArena m bits source arena top phase h
  have hChildA:=next_address n rootBits initialArena m bits source arena top phase
    (NLARootFactorNormalization.childArena 4 m k frame) h hm hAllocation
  have hTop:=h.2.2.2.1
  have hPhase:=h.2.2.2.2
  have hM:=h.1
  have hBits:=effective_precision_cap n rootBits initialArena (growth n rootBits) m bits source arena top phase h
  have hB:=factor_precision_cap n rootBits initialArena (growth n rootBits) m bits source arena top phase h
  have hFrame:=child_top m k frame hk
  obtain ⟨hInner,hOuter⟩:=normalization_sources m k frame hk
  constructor <;> intro q hq <;>
    simp only [returnWords,List.mem_cons,List.not_mem_nil,or_false] at hq <;>
    dsimp only [wordCap] <;>
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem factor_overhead
    (n rootBits initialArena m bits source arena top phase k frame Fo Go tag : ℕ)
    (h : profile n rootBits initialArena (growth n rootBits) m bits source arena top phase)
    (hm : 2≤m) (hk : k≤m) (hSource : source≤arena)
    (hWork : arena+2*m≤frame) (hFo : Fo≤frame) (hGo : Go≤frame) (hTag : tag≤3)
    (hAllocation : NLARootFactorNormalization.childArena 4 m k frame+1≤growth n rootBits*(arena+1)) :
    NLARootRecursiveCertifiedFactorBody.factorOverhead m bits k source arena (arena+2*m)
      top phase Fo Go tag frame≤NLARootFactorNormalization.clock 4 m k+
        352*Nat.clog 2 (wordCap n rootBits initialArena+1)+23*k+23*m+662 := by
  have caps:=factor_words n rootBits initialArena m bits source arena top phase k frame Fo Go tag
    h hm hk hSource hWork hFo hGo hTag hAllocation
  exact NLARootSavedReturnClock.factor_overhead_bound m bits k source arena (arena+2*m) top phase
    Fo Go tag frame (wordCap n rootBits initialArena) caps.1 (fun _=>caps.2)

theorem derivative_request
    (n rootBits initialArena m bits source arena top phase : ℕ)
    (h : profile n rootBits initialArena (growth n rootBits) m bits source arena top phase)
    (hm : 200<m) :
    childExponent m (derivativeDegree m) (dilation m) (effectiveRequest m bits)≤precisionCap n rootBits := by
  have hD:=derivative_degree_bounds m hm
  have hd : derivativeDegree m≤m := by omega
  have hStep : childExponent m (derivativeDegree m) (dilation m) (effectiveRequest m bits)+1≤
      precisionMultiplier n*(effectiveRequest m bits+1) := by
    simpa only [dilation] using derivative_precision_linear n m (derivativeDegree m) (effectiveRequest m bits) h.1 hd
  have hNext:=NLARootRecursionPrecisionEnvelope.step_cap n rootBits (callLevel n m)
    (effectiveRequest m bits) (childExponent m (derivativeDegree m) (dilation m) (effectiveRequest m bits)) h.2.1 hStep
  have hP:=hNext.trans (request_cap_mono n rootBits (callLevel n m+1) (depthRank n+1)
    (by dsimp only [callLevel];omega))
  change childExponent m (derivativeDegree m) (dilation m) (effectiveRequest m bits)≤
    requestCap n rootBits (depthRank n+1)
  omega

theorem derivative_words
    (n rootBits initialArena m bits source arena top phase : ℕ)
    (h : profile n rootBits initialArena (growth n rootBits) m bits source arena top phase)
    (hm : 200<m) (hSource : source≤arena) :
    ∀ q∈savedWords m (effectiveRequest m bits) source (arena+2*m) top phase
      (precisionB m (effectiveRequest m bits)) (derivativeDegree m)
      (NLAHighDerivativeSetup.outputBase m (arena+2*m))
      (NLAHighDerivativeSetup.workspaceEnd m (arena+2*m))
      (childExponent m (derivativeDegree m) (dilation m) (effectiveRequest m bits)),
      q≤wordCap n rootBits initialArena := by
  have hParentA:=parent_address n rootBits initialArena m bits source arena top phase h
  have hChildP:=derivative_profile n rootBits initialArena m bits source arena top phase h hm
  have hChildA:=parent_address n rootBits initialArena (derivativeDegree m)
    (childExponent m (derivativeDegree m) (dilation m) (effectiveRequest m bits))
    (NLAHighDerivativeSetup.outputBase m (arena+2*m)) (derivativeArena m arena) (derivativeArena m arena) 1 hChildP
  have hRequest:=derivative_request n rootBits initialArena m bits source arena top phase h hm
  have hBits:=effective_precision_cap n rootBits initialArena (growth n rootBits) m bits source arena top phase h
  have hB:=factor_precision_cap n rootBits initialArena (growth n rootBits) m bits source arena top phase h
  have hTop:=h.2.2.2.1
  have hPhase:=h.2.2.2.2
  have hM:=h.1
  have hd : derivativeDegree m≤m := by have hh:=derivative_degree_bounds m hm;omega
  have hFrame : NLAHighDerivativeSetup.workspaceEnd m (arena+2*m)≤derivativeArena m arena := by
    dsimp only [derivativeArena]
    omega
  have hLayout : arena+2*m≤NLAHighDerivativeSetup.workspaceEnd m (arena+2*m) ∧
      NLAHighDerivativeSetup.outputBase m (arena+2*m)≤NLAHighDerivativeSetup.workspaceEnd m (arena+2*m) := by
    dsimp only [NLAHighDerivativeSetup.outputBase,NLAHighDerivativeSetup.workspaceEnd]
    constructor <;> omega
  intro q hq
  simp only [savedWords,List.mem_cons,List.not_mem_nil,or_false] at hq
  dsimp only [wordCap]
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem derivative_return_clock
    (n rootBits initialArena m bits source arena top phase : ℕ)
    (h : profile n rootBits initialArena (growth n rootBits) m bits source arena top phase)
    (hm : 200<m) (hSource : source≤arena) :
    NLARootDerivativeReturnExecution.returnClock
      (savedWords m (effectiveRequest m bits) source (arena+2*m) top phase
        (precisionB m (effectiveRequest m bits)) (derivativeDegree m)
        (NLAHighDerivativeSetup.outputBase m (arena+2*m))
        (NLAHighDerivativeSetup.workspaceEnd m (arena+2*m))
        (childExponent m (derivativeDegree m) (dilation m) (effectiveRequest m bits)))
      ≤176*Nat.clog 2 (wordCap n rootBits initialArena+1)+237 := by
  exact NLARootSavedReturnClock.derivative_words_returnClock_bound m (effectiveRequest m bits) source
    (arena+2*m) top phase (precisionB m (effectiveRequest m bits)) (derivativeDegree m)
    (NLAHighDerivativeSetup.outputBase m (arena+2*m))
    (NLAHighDerivativeSetup.workspaceEnd m (arena+2*m))
    (childExponent m (derivativeDegree m) (dilation m) (effectiveRequest m bits))
    (wordCap n rootBits initialArena) (derivative_words n rootBits initialArena m bits source arena top phase h hm hSource)

end NLARootRecursionGlobalWords
end
