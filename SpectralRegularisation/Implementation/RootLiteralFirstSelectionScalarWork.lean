module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionDataWork

@[expose] public section

/-! Scalar and metadata facts produced before the original first selection.
Least-level conversion reuses the reviewed InitialParameters5 proof argument;
the present branch stops before any old-pole initializer. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLARootLocalStagePotential

def policyInput (s : MachineState) : MachineState :=
  {NLARootInitialPhasePolicy.policyState {s with pc:=0} with pc:=0}

structure ScalarFields (n : ℕ) (delta : ℝ) (s : MachineState) : Prop where
  dimension : s.indices 0=n
  delta_value : s.registers 90000=delta
  level : s.indices 91010=NLARootRealDyadicCount.ceiling (64*(n:ℝ)/delta)
  m_value : s.indices 107700=paperM n 0
  k_value : s.indices 107710=paperK n
  helper_depth : s.indices 107800=NLARootInitialPhasePolicy.initialDepth n

theorem raw_literal_level (n : ℕ) (A : CMatrix n) (delta : ℝ) :
    NLARootSeedRealPrecisionExecution.countLevel (NLARootSeedLiteralPrefix.literalInput n A delta)=
      NLARootRealDyadicCount.ceiling (64*(n:ℝ)/delta) := by
  have f:=NLARootSeedLiteralPrefix.literal_input_fields n A delta
  unfold NLARootSeedRealPrecisionExecution.countLevel NLARootSeedRealPrecisionExecution.countInput
  rw [f.2.1,f.2.2.2.1]
  congr 1
  ring

theorem strong_scalar_fields {n : ℕ} {A : CMatrix n} {delta : ℝ}
    {seed normalized : MachineState}
    (c : NLARootSeedNormalizedStrong.Certificate
      (NLARootSeedLiteralPrefix.literalInput n A delta) seed normalized) :
    normalized.indices 0=n ∧ normalized.registers 90000=delta ∧
      normalized.indices 91010=NLARootRealDyadicCount.ceiling (64*(n:ℝ)/delta) := by
  have f:=NLARootSeedLiteralPrefix.literal_input_fields n A delta
  exact ⟨c.normalized.original.dimension.trans f.2.1,
    c.normalized.original.saved_delta.trans f.2.2.2.1,
    c.normalized.original.level.trans (raw_literal_level n A delta)⟩

theorem phase_radius_frames {normalized phase radius : MachineState}
    (hp : NLARootPhaseParameters.Result (policyInput normalized) phase)
    (hr : NLARootPaperDyadicRadius.Result {phase with pc:=0} radius) :
    radius.memory=normalized.memory ∧ radius.registers 90000=normalized.registers 90000 ∧
      ∀ i : ℕ,(i<107700 ∨ 108000 ≤ i) → radius.indices i=normalized.indices i := by
  have hPolicyMem : (policyInput normalized).memory=normalized.memory := rfl
  have hPolicyReal : (policyInput normalized).registers=normalized.registers := rfl
  refine ⟨hr.memory.trans (hp.memory.trans hPolicyMem),?_,?_⟩
  · exact (hr.reals 90000 (Or.inl (by decide))).trans
      ((congrFun hp.reals 90000).trans (congrFun hPolicyReal 90000))
  · intro i hi
    exact (hr.indices i (by omega) (by omega)).trans
      ((hp.indices i (by omega) (by omega) (by omega)).trans
        (NLARootInitialPhasePolicy.index_frame {normalized with pc:=0} i (by omega) (by omega)))

theorem phase_radius_scalar_fields {n : ℕ} {A : CMatrix n} {delta : ℝ}
    {seed normalized phase radius : MachineState}
    (c : NLARootSeedNormalizedStrong.Certificate
      (NLARootSeedLiteralPrefix.literalInput n A delta) seed normalized)
    (hp : NLARootPhaseParameters.Result (policyInput normalized) phase)
    (hr : NLARootPaperDyadicRadius.Result {phase with pc:=0} radius) :
    ScalarFields n delta radius := by
  obtain ⟨hN,hD,hL⟩:=strong_scalar_fields c
  obtain ⟨hm,hd,hFrame⟩:=phase_radius_frames hp hr
  have hPolicyN : (policyInput normalized).indices 0=n :=
    (NLARootInitialPhasePolicy.index_frame {normalized with pc:=0} 0 (by decide) (by decide)).trans hN
  have hPolicyDepth : (policyInput normalized).indices 107800=
      NLARootInitialPhasePolicy.initialDepth n := by
    simp only [policyInput,NLARootInitialPhasePolicy.policyState,Function.update_self,hN]
  refine {
    dimension:=(hFrame 0 (Or.inl (by decide))).trans hN
    delta_value:=hd.trans hD
    level:=(hFrame 91010 (Or.inl (by decide))).trans hL
    m_value:=?_
    k_value:=?_
    helper_depth:=?_ }
  · have hM:=(hr.indices 107700 (by decide) (by decide)).trans hp.m_value
    rw [hPolicyN,hPolicyDepth] at hM
    exact hM
  · have hK:=(hr.indices 107710 (by decide) (by decide)).trans hp.k_value
    simpa only [hPolicyN,paperK] using hK
  · exact (hr.indices 107800 (by decide) (by decide)).trans (hp.depth.trans hPolicyDepth)

theorem least_level_positive (n : ℕ) (delta : ℝ) (hn : 2 ≤ n)
    (hd : 0<delta) (hu : delta<1/2) :
    1 ≤ NLARootRealDyadicCount.ceiling (64*(n:ℝ)/delta) := by
  have hCover:=NLARootRealDyadicCount.ceiling_spec (64*(n:ℝ)/delta)
  by_contra h
  have hz : NLARootRealDyadicCount.ceiling (64*(n:ℝ)/delta)=0 := by omega
  rw [hz,pow_zero] at hCover
  have hm:=(div_le_iff₀ hd).mp hCover
  have hN : (2:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

end NLARootLiteralFirstSelection
end
