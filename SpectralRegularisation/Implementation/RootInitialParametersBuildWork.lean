module

public import SpectralRegularisation.Implementation.RootInitialParametersFieldsWork

@[expose] public section

/-! Every Parameters field is built from the actual history. Feasibility,
strict next failure and largest-dyadic bounds are transported from the
executed19-op radius producer, not supplied by the caller. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialParameters
open DeterministicSpectralRegularisation NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

theorem parameters_of_history {n q R : ℕ} {A : CMatrix n} {delta : ℝ} {final : MachineState}
    (h : NLARootLiteralInitialReference.InitialHistory n q R A delta final) :
    ∃ p : Parameters,Words n delta final p ∧ Largest p := by
  obtain ⟨hn,hd,hu,hA,hN,hD,hLp,hL,hM,hK⟩:=history_fields h
  rcases h with ⟨seed,normalized,c,ri,r,hRadius,f,ir,hDelta,hLevel,hm,hk⟩
  have hFL : final.indices 91010=r.indices 91010 :=
    ir.high_indices 91010 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnRi : ri.indices 0=n :=
    (hRadius.indices 0 (by decide) (by decide)).symm.trans f.dimension
  have hdR : r.registers 90000=delta := (ir.reals 90000 (by decide) (by decide)).symm.trans hD
  have hdRi : ri.registers 90000=delta :=
    (hRadius.reals 90000 (Or.inl (by decide))).symm.trans hdR
  have hmRi : ri.indices 107700=paperM n 0 :=
    (hRadius.indices 107700 (by decide) (by decide)).symm.trans (hm.trans (initial_m_paper n))
  have hLRi : ri.indices 91010=final.indices 91010 :=
    (hRadius.indices 91010 (by decide) (by decide)).symm.trans hFL.symm
  have hThreshold : NLARootPaperDyadicRadius.threshold ri=
      delta^2*(paperM n 0:ℝ)/((2:ℝ)^40*(n:ℝ)^2*(final.indices 91010:ℝ)) := by
    simp only [NLARootPaperDyadicRadius.threshold,hnRi,hdRi,hmRi,hLRi]
  have hRF : final.registers 106180=r.registers 106180 := ir.incoming_radius
  let p : Parameters :=
    { n:=n
      depth:=0
      L:=final.indices 91010
      delta:=delta
      radius:=final.registers 106180
      order:=hn
      delta_positive:=hd
      delta_half:=hu
      level_positive:=hLp
      level_cover:=by rw [hL];exact NLARootRealDyadicCount.ceiling_spec _
      level_minimal:=by
        intro l hl
        rw [hL] at hl
        exact NLARootRealDyadicCount.ceiling_min _ l hl
      radius_positive:=by rw [hRF];exact hRadius.positive
      radius_dyadic:=⟨-(r.indices 107701:ℤ),by rw [hRF];exact hRadius.radius_zpow⟩
      radius_feasible:=by rw [hRF,←hThreshold];exact hRadius.feasible
      radius_next:=by rw [hRF,←hThreshold];exact hRadius.next_failure }
  refine ⟨p,⟨rfl,rfl,rfl,rfl,rfl,hN,hD,hM,hK⟩,?_⟩
  intro j hj
  change ((2:ℝ)^j)^2 ≤ delta^2*(paperM n 0:ℝ)/
    ((2:ℝ)^40*(n:ℝ)^2*(final.indices 91010:ℝ)) at hj
  have hc : ((2:ℝ)^j)^2 ≤ NLARootPaperDyadicRadius.threshold ri := by rw [hThreshold];exact hj
  change (2:ℝ)^j ≤ final.registers 106180
  rw [hRF]
  exact hRadius.largest_dyadic j hc

end NLARootInitialParameters
end
