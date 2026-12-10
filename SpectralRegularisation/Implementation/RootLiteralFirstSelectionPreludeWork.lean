module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionParametersWork
public import SpectralRegularisation.Implementation.RootPaperDyadicRadiusRuntimeWork

@[expose] public section

/-! Actual phase and radius stages before the first selection. All scalar
inputs are obtained from the retained strong normalized-seed certificate.
The radius clock uses the actual least-level cover; raw arbitrary L is not
assigned a logarithmic execution bound. Reused phase/radius kernels are
attributed to their independently reviewed cohorts, without new credit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLARootLocalStagePotential

theorem phase_radius_correct {n : ℕ} {A : CMatrix n} {delta : ℝ}
    (hn : 2 ≤ n) (hd : 0<delta) (hu : delta<1/2)
    {seed normalized : MachineState}
    (c : NLARootSeedNormalizedStrong.Certificate
      (NLARootSeedLiteralPrefix.literalInput n A delta) seed normalized) :
    ∃ (tp tr : ℕ) (phase radius : MachineState),
      execute NLARootPhaseParametersProgram.phaseProgram tp (policyInput normalized)=some phase ∧
      Halted NLARootPhaseParametersProgram.phaseProgram phase ∧
      tp ≤ 10000*(n+1) ∧
      NLARootPhaseParameters.Result (policyInput normalized) phase ∧
      execute NLARootPaperDyadicRadius.radiusProgram tr {phase with pc:=0}=some radius ∧
      Halted NLARootPaperDyadicRadius.radiusProgram radius ∧
      NLARootPaperDyadicRadius.Result {phase with pc:=0} radius ∧
      tr=4*radius.indices 107701+16 ∧ tr ≤ 200*(normalized.indices 91010+1) ∧
      ScalarFields n delta radius := by
  obtain ⟨hN,hD,hL⟩:=strong_scalar_fields c
  have hPN : (policyInput normalized).indices 0=n :=
    (NLARootInitialPhasePolicy.index_frame {normalized with pc:=0} 0 (by decide) (by decide)).trans hN
  obtain ⟨tp,phase,heP,hhP,htP,hp⟩:=
    NLARootPhaseParameters.phaseProgram_correct (policyInput normalized) rfl (by rw [hPN];exact hn)
  have hPhaseN : phase.indices 0=n := hp.dimension.trans hPN
  have hPhaseD : phase.registers 90000=delta := (congrFun hp.reals 90000).trans hD
  have hPhaseL : phase.indices 91010=normalized.indices 91010 :=
    (hp.indices 91010 (by decide) (by decide) (Or.inl (by decide))).trans
      (NLARootInitialPhasePolicy.index_frame {normalized with pc:=0} 91010 (by decide) (by decide))
  have hLevel : 1 ≤ phase.indices 91010 := by
    rw [hPhaseL,hL]
    exact least_level_positive n delta hn hd hu
  have hMUpper : phase.indices 107700 ≤ phase.indices 0 := by
    rw [hp.dimension]
    exact hp.m_upper
  obtain ⟨radius,heR,hhR,_,hr⟩:=NLARootPaperDyadicRadius.radiusProgram_correct
    {phase with pc:=0} rfl (by simpa only [hPhaseN] using hn) hLevel hp.m_positive hMUpper
    (by simpa only [hPhaseD] using hd) (by simpa only [hPhaseD] using hu)
  have hCover : 64*(phase.indices 0:ℝ)/phase.registers 90000 ≤ (2:ℝ)^(phase.indices 91010) := by
    rw [hPhaseN,hPhaseD,hPhaseL,hL]
    exact NLARootRealDyadicCount.ceiling_spec _
  have hClock:=NLARootPaperDyadicRadius.radiusProgram_cover_clock {phase with pc:=0}
    (by simpa only [hPhaseN] using hn) hLevel hp.m_positive hMUpper
    (by simpa only [hPhaseD] using hd) (by simpa only [hPhaseD] using hu) hCover
  refine ⟨tp,4*NLARootPaperDyadicRadius.halvingCount
    (NLARootPaperDyadicRadius.threshold {phase with pc:=0})+16,phase,radius,
    heP,hhP,?_,hp,heR,hhR,hr,?_,?_,phase_radius_scalar_fields c hp hr⟩
  · simpa only [hPN] using htP
  · rw [hr.count_value]
  · simpa only [hPhaseL] using hClock.2

end NLARootLiteralFirstSelection
end
