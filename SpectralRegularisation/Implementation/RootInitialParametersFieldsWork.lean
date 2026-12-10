module

public import SpectralRegularisation.Implementation.RootInitialParametersDataWork

@[expose] public section

/-! The actual retained seed/radius/initializer history supplies the
original domain and final scalar words. No least-counter or radius
certificate is a new raw-machine premise. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialParameters
open DeterministicSpectralRegularisation NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

theorem initial_m_paper (n : ℕ) :
    NLARootPhaseParameters.phaseM n (NLARootInitialPhasePolicy.initialDepth n)=paperM n 0 := by
  rfl

theorem history_fields {n q R : ℕ} {A : CMatrix n} {delta : ℝ} {final : MachineState}
    (h : NLARootLiteralInitialReference.InitialHistory n q R A delta final) :
    2 ≤ n ∧ 0 < delta ∧ delta < 1/2 ∧ ‖A‖ ≤ 1 ∧
      final.indices 0=n ∧ final.registers 90000=delta ∧
      1 ≤ final.indices 91010 ∧
      final.indices 91010=NLARootRealDyadicCount.ceiling (64*(n:ℝ)/delta) ∧
      final.indices 107700=paperM n 0 ∧ final.indices 107710=paperK n := by
  rcases h with ⟨seed,normalized,c,ri,r,hRadius,f,ir,hDelta,hLevel,hm,hk⟩
  have fields:=NLARootSeedLiteralPrefix.literal_input_fields n A delta
  have hSaved : normalized.registers 90000=delta :=
    c.normalized.original.saved_delta.trans fields.2.2.2.1
  have hDeltaR : r.registers 90000=delta := hDelta.trans hSaved
  have hDeltaF : final.registers 90000=delta :=
    (ir.reals 90000 (by decide) (by decide)).trans hDeltaR
  have hHigh (i : ℕ) (hi : i∈[91010,107700,107710]) : final.indices i=r.indices i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;>
      exact ir.high_indices _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hLevelRaw : normalized.indices 91010=
      NLARootRealDyadicCount.ceiling (64*(n:ℝ)/delta) := by
    rw [c.normalized.original.level]
    unfold NLARootSeedRealPrecisionExecution.countLevel NLARootSeedRealPrecisionExecution.countInput
    rw [fields.2.1,fields.2.2.2.1]
    congr 1
    ring
  refine ⟨f.order,?_,?_,f.input_norm,ir.dimension.trans f.dimension,hDeltaF,?_,?_,?_,?_⟩
  · simpa only [hDeltaR] using f.delta_positive
  · simpa only [hDeltaR] using f.delta_half
  · rw [hHigh 91010 (by decide)]
    exact f.level_positive
  · exact ((hHigh 91010 (by decide)).trans hLevel).trans hLevelRaw
  · exact (hHigh 107700 (by decide)).trans (hm.trans (initial_m_paper n))
  · simpa only [paperK] using (hHigh 107710 (by decide)).trans hk

end NLARootInitialParameters
end
