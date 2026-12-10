module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionScalarWork

@[expose] public section

/-! Every paper parameter is produced before the original first selection.
This is an attributed adaptation of the independently reviewed Initial5
constructor to the pre-perturbation radius snapshot. No old-pole history,
counter witness, radius certificate or parameter record is a raw input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLARootLocalStagePotential

def ParameterWords (n : ℕ) (delta : ℝ) (s : MachineState) (p : Parameters) : Prop :=
  p.n=n ∧ p.depth=0 ∧ p.delta=delta ∧ p.L=s.indices 91010 ∧ p.radius=s.registers 106180

theorem parameters_from_radius (n : ℕ) (A : CMatrix n) (delta : ℝ)
    (hn : 2 ≤ n) (hd : 0<delta) (hu : delta<1/2)
    (phase radius : MachineState) (h : ScalarFields n delta radius)
    (hr : NLARootPaperDyadicRadius.Result {phase with pc:=0} radius) :
    ∃ p : Parameters,ParameterWords n delta radius p ∧
      (∀ j : ℤ,((2:ℝ)^j)^2 ≤ delta^2*(paperM n 0:ℝ)/
        ((2:ℝ)^40*(n:ℝ)^2*(p.L:ℝ)) → (2:ℝ)^j ≤ p.radius) ∧
      H p=NLASeedOriginalCompleteCertificate.paperH (NLARootSeedLiteralPrefix.literalInput n A delta) := by
  have hN : phase.indices 0=n := (hr.indices 0 (by decide) (by decide)).symm.trans h.dimension
  have hD : phase.registers 90000=delta :=
    (hr.reals 90000 (Or.inl (by decide))).symm.trans h.delta_value
  have hM : phase.indices 107700=paperM n 0 :=
    (hr.indices 107700 (by decide) (by decide)).symm.trans h.m_value
  have hL : phase.indices 91010=radius.indices 91010 :=
    (hr.indices 91010 (by decide) (by decide)).symm
  have hThreshold : NLARootPaperDyadicRadius.threshold {phase with pc:=0}=
      delta^2*(paperM n 0:ℝ)/((2:ℝ)^40*(n:ℝ)^2*(radius.indices 91010:ℝ)) := by
    simp only [NLARootPaperDyadicRadius.threshold,hN,hD,hM,hL]
  let p : Parameters :=
    { n:=n
      depth:=0
      L:=radius.indices 91010
      delta:=delta
      radius:=radius.registers 106180
      order:=hn
      delta_positive:=hd
      delta_half:=hu
      level_positive:=by rw [h.level];exact least_level_positive n delta hn hd hu
      level_cover:=by rw [h.level];exact NLARootRealDyadicCount.ceiling_spec _
      level_minimal:=by
        intro l hl
        rw [h.level] at hl
        exact NLARootRealDyadicCount.ceiling_min _ l hl
      radius_positive:=hr.positive
      radius_dyadic:=⟨-(radius.indices 107701:ℤ),hr.radius_zpow⟩
      radius_feasible:=by rw [←hThreshold];exact hr.feasible
      radius_next:=by rw [←hThreshold];exact hr.next_failure }
  refine ⟨p,⟨rfl,rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · intro j hj
    change ((2:ℝ)^j)^2 ≤ delta^2*(paperM n 0:ℝ)/
      ((2:ℝ)^40*(n:ℝ)^2*(radius.indices 91010:ℝ)) at hj
    have hc : ((2:ℝ)^j)^2 ≤ NLARootPaperDyadicRadius.threshold {phase with pc:=0} := by
      rw [hThreshold]
      exact hj
    exact hr.largest_dyadic j hc
  · have f:=NLARootSeedLiteralPrefix.literal_input_fields n A delta
    unfold H NLASeedOriginalCompleteCertificate.paperH
    change (2:ℝ)^((256*n*radius.indices 91010)^8)=
      (2:ℝ)^((256*(NLARootSeedLiteralPrefix.literalInput n A delta).indices 0*
        NLARootSeedRealPrecisionExecution.countLevel (NLARootSeedLiteralPrefix.literalInput n A delta))^8)
    rw [h.level,f.2.1,raw_literal_level]

theorem ParameterWords.transfer {n : ℕ} {delta : ℝ} {old new : MachineState} {p : Parameters}
    (h : ParameterWords n delta old p) (hL : new.indices 91010=old.indices 91010)
    (hr : new.registers 106180=old.registers 106180) : ParameterWords n delta new p :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1.trans hL.symm,h.2.2.2.2.trans hr.symm⟩

end NLARootLiteralFirstSelection
end
