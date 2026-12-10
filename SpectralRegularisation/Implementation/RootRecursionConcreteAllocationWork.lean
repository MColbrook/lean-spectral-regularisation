module

public import SpectralRegularisation.Implementation.RootRecursionGlobalProfileWork
public import SpectralRegularisation.Implementation.RootSmallRecoveryExecutionWork
public import SpectralRegularisation.Implementation.RootLargeRecoveryHandoffWork

@[expose] public section

/-! One explicit growth factor closes the actual returned-factor allocation
step. The cubic frontier hypotheses are the outputs of the already checked
placed small and certified large paths, not raw machine-input assumptions.
All caps/growth factors remain proof-only. Actual global time is separate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursionConcreteAllocation
open NLARootRecursionGlobalProfile NLARootRecursionPrecisionEnvelope
  NLARootRecursionAddressEnvelope NLARootRecursionSize NLARootStableResult
  NLARootPrecisionProgram

def precisionCap (n rootBits : ℕ) : ℕ := requestCap n rootBits (depthRank n+1)
def growth (n rootBits : ℕ) : ℕ := 10000000*(n+1)^3+precisionCap n rootBits+1000

theorem growth_positive (n rootBits : ℕ) : 1≤growth n rootBits := by
  dsimp only [growth]
  omega

theorem growth_derivative (n rootBits : ℕ) : 8*n+25≤growth n rootBits := by
  dsimp only [growth]
  nlinarith [Nat.zero_le (n^2),Nat.zero_le (n^3),Nat.zero_le (precisionCap n rootBits)]

theorem effective_precision_cap
    (n rootBits initialArena gamma m bits source arena top phase : ℕ)
    (h : profile n rootBits initialArena gamma m bits source arena top phase) :
    effectiveRequest m bits+1≤precisionCap n rootBits := by
  exact h.2.1.trans (request_cap_mono n rootBits (callLevel n m) (depthRank n+1)
    (by dsimp only [callLevel];omega))

theorem factor_precision_cap
    (n rootBits initialArena gamma m bits source arena top phase : ℕ)
    (h : profile n rootBits initialArena gamma m bits source arena top phase) :
    precisionB m (effectiveRequest m bits)+1≤precisionCap n rootBits := by
  have hStep:=NLARootRecursionPrecisionEnvelope.step_cap n rootBits (callLevel n m)
    (effectiveRequest m bits) (precisionB m (effectiveRequest m bits)) h.2.1
    (factor_precision_linear n m (effectiveRequest m bits) h.1)
  exact hStep.trans (request_cap_mono n rootBits (callLevel n m+1) (depthRank n+1)
    (by dsimp only [callLevel];omega))

theorem factor_precision_clog
    (n rootBits initialArena gamma m bits source arena top phase : ℕ)
    (h : profile n rootBits initialArena gamma m bits source arena top phase) :
    Nat.clog 2 (precisionB m (effectiveRequest m bits)+9)≤precisionCap n rootBits+8 := by
  have hp:=factor_precision_cap n rootBits initialArena gamma m bits source arena top phase h
  have hc : Nat.clog 2 (precisionB m (effectiveRequest m bits)+9)≤
      precisionB m (effectiveRequest m bits)+9 :=
    Nat.clog_le_of_le_pow (pow_two_dominates _)
  omega

theorem polynomial_slack (m : ℕ) :
    64*(m+1)^2+562*m+4000000*(m+1)^3+900≤5000000*(m+1)^3 := by
  nlinarith [Nat.zero_le m,Nat.zero_le (m^2),Nat.zero_le (m^3)]

theorem growth_step (n rootBits parent child : ℕ)
    (h : child+1≤2*parent+5000000*(n+1)^3+precisionCap n rootBits+1000) :
    child+1≤growth n rootBits*(parent+1) := by
  have hg : 2≤growth n rootBits := by dsimp only [growth];omega
  have hParent:=Nat.mul_le_mul_right parent hg
  dsimp only [growth] at hParent ⊢
  nlinarith only [h,hParent,Nat.zero_le ((n+1)^3)]

theorem small_child_allocation
    (n rootBits initialArena gamma m bits source arena top phase k frame : ℕ)
    (h : profile n rootBits initialArena gamma m bits source arena top phase)
    (hk : k≤m)
    (hFrame : frame≤NLARootSmallRecovery.factorArena m (effectiveRequest m bits) (arena+2*m)+4000000*(m+1)^3) :
    NLARootFactorNormalization.childArena 4 m k frame+1≤growth n rootBits*(arena+1) := by
  have hPrecision:=factor_precision_clog n rootBits initialArena gamma m bits source arena top phase h
  have hArena : NLARootSmallRecovery.factorArena m (effectiveRequest m bits) (arena+2*m)=
      2*(arena+2*m)+280*m+Nat.clog 2 (precisionB m (effectiveRequest m bits)+9)+279 := by
    exact query_factor_arena_formula m (precisionB m (effectiveRequest m bits)) (arena+2*m)
  have hChild:=normalization_arena_formula m k frame hk
  have hSlack:=polynomial_slack m
  have hPower:=Nat.pow_le_pow_left (Nat.add_le_add_right h.1 1) 3
  apply growth_step n rootBits arena (NLARootFactorNormalization.childArena 4 m k frame)
  nlinarith only [hFrame,hArena,hChild,hPrecision,hSlack,hPower,Nat.zero_le ((m+1)^2)]

theorem large_child_allocation
    (n rootBits initialArena gamma m bits source arena top phase k frame queryArena : ℕ)
    (h : profile n rootBits initialArena gamma m bits source arena top phase)
    (hk : k≤m) (hQuery : queryArena≤arena+32*(m+1)^2)
    (hFrame : frame≤NLARootLargeRecoveryHandoff.factorArena m (effectiveRequest m bits) queryArena+4000000*(m+1)^3) :
    NLARootFactorNormalization.childArena 4 m k frame+1≤growth n rootBits*(arena+1) := by
  have hPrecision:=factor_precision_clog n rootBits initialArena gamma m bits source arena top phase h
  have hArena : NLARootLargeRecoveryHandoff.factorArena m (effectiveRequest m bits) queryArena=
      2*queryArena+280*m+Nat.clog 2 (precisionB m (effectiveRequest m bits)+9)+279 := by
    exact query_factor_arena_formula m (precisionB m (effectiveRequest m bits)) queryArena
  have hChild:=normalization_arena_formula m k frame hk
  have hSlack:=polynomial_slack m
  have hPower:=Nat.pow_le_pow_left (Nat.add_le_add_right h.1 1) 3
  apply growth_step n rootBits arena (NLARootFactorNormalization.childArena 4 m k frame)
  nlinarith only [hFrame,hQuery,hArena,hChild,hPrecision,hSlack,hPower,Nat.zero_le m]

theorem child_top (m k frame : ℕ) (hk : k≤m) :
    frame+18≤NLARootFactorNormalization.childArena 4 m k frame := by
  rw [normalization_arena_formula m k frame hk]
  omega

theorem small_factor_child_profile
    (n rootBits initialArena m bits source arena top phase k frame d childSource childPhase : ℕ)
    (h : profile n rootBits initialArena (growth n rootBits) m bits source arena top phase)
    (hk : k≤m) (hd : d<m) (hLarge : 200<m → 50*d≤49*m)
    (hFrame : frame≤NLARootSmallRecovery.factorArena m (effectiveRequest m bits) (arena+2*m)+4000000*(m+1)^3)
    (hPhase : childPhase≤3) :
    profile n rootBits initialArena (growth n rootBits) d (precisionB m (effectiveRequest m bits))
      childSource (NLARootFactorNormalization.childArena 4 m k frame) (frame+18) childPhase := by
  exact factor_child_profile n rootBits initialArena (growth n rootBits) m bits source arena top phase d
    childSource (NLARootFactorNormalization.childArena 4 m k frame) (frame+18) childPhase h
    (growth_positive n rootBits) hd hLarge
    (small_child_allocation n rootBits initialArena (growth n rootBits) m bits source arena top phase k frame h hk hFrame)
    (child_top m k frame hk) hPhase

theorem large_factor_child_profile
    (n rootBits initialArena m bits source arena top phase k frame queryArena d childSource childPhase : ℕ)
    (h : profile n rootBits initialArena (growth n rootBits) m bits source arena top phase)
    (hk : k≤m) (hd : d<m) (hLarge : 200<m → 50*d≤49*m)
    (hQuery : queryArena≤arena+32*(m+1)^2)
    (hFrame : frame≤NLARootLargeRecoveryHandoff.factorArena m (effectiveRequest m bits) queryArena+4000000*(m+1)^3)
    (hPhase : childPhase≤3) :
    profile n rootBits initialArena (growth n rootBits) d (precisionB m (effectiveRequest m bits))
      childSource (NLARootFactorNormalization.childArena 4 m k frame) (frame+18) childPhase := by
  exact factor_child_profile n rootBits initialArena (growth n rootBits) m bits source arena top phase d
    childSource (NLARootFactorNormalization.childArena 4 m k frame) (frame+18) childPhase h
    (growth_positive n rootBits) hd hLarge
    (large_child_allocation n rootBits initialArena (growth n rootBits) m bits source arena top phase
      k frame queryArena h hk hQuery hFrame)
    (child_top m k frame hk) hPhase

theorem derivative_profile
    (n rootBits initialArena m bits source arena top phase : ℕ)
    (h : profile n rootBits initialArena (growth n rootBits) m bits source arena top phase)
    (hm : 200<m) :
    profile n rootBits initialArena (growth n rootBits) (NLARootSplitNumerics.derivativeDegree m)
      (childExponent m (NLARootSplitNumerics.derivativeDegree m) (NLARootSplitNumerics.dilation m)
        (effectiveRequest m bits))
      (NLAHighDerivativeSetup.outputBase m (arena+2*m)) (derivativeArena m arena)
      (derivativeArena m arena) 1 := by
  exact derivative_child_profile n rootBits initialArena (growth n rootBits) m bits source arena top phase
    h hm (growth_derivative n rootBits)

end NLARootRecursionConcreteAllocation
end
