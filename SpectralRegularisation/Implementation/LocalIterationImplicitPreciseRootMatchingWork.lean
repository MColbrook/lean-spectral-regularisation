module

public import SpectralRegularisation.Implementation.LocalIterationImplicitPreciseRootExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationImplicitRootMatchingWork

@[expose] public section

/-! Actual matched roots after computing the requested precision internally.
Only the history envelope H<=2^T remains conditional. It must be derived
from the executed iteration, rather than passed to the final Main theorem.
All true roots and their alignment are proof-side existential witnesses. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationImplicitReference
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALocalIterationImplicitReference NLALocalIterationImplicitReference
  NLALocalIterationPreciseRootProgram NLALocalIterationRootPrecisionProgram
open scoped BigOperators

theorem rootProgram_matched_correct (initial : MachineState) (hpc : initial.pc=0)
    (hGeometry : Geometry initial) (H : ℝ) (hH : 0 < H)
    (hCap : H <= (2:ℝ)^NLALocalIterationRootPrecisionProgram.exponent
      (order initial) (initial.indices 91010)) :
    ∃ ticks final,execute rootProgram ticks initial=some final ∧ Halted rootProgram final ∧
      final.pc=size ∧ Result (prepared initial) final ∧
      final.indices 4500=NLALocalIterationRootPrecisionProgram.requestedBits
        (order initial) (initial.indices 91010) ∧
      final.indices 98008=NLALocalIterationRootPrecisionProgram.exponent
        (order initial) (initial.indices 91010) ∧
      (ticks:ℝ) <= timeBudget initial ∧
      ∃ μ : Fin (order initial) → ℂ,
        (currentMatrix initial).charpoly=∏ i,(X-C (μ i)) ∧ (∀ i,‖μ i‖ <= 2) ∧
        ∀ i,‖readComplex final.memory (final.indices 96081) i.val-μ i‖ <=
          (H^(60*order initial))⁻¹ := by
  obtain ⟨ticks,final,he,hh,hpcf,hResult,hBits,hT,ht⟩:=rootProgram_correct initial hpc hGeometry
  refine ⟨ticks,final,he,hh,hpcf,hResult,hBits,hT,ht,?_⟩
  have hb : NLALocalIterationRootMatchingPrecision.request (order (prepared initial))
      (exponent (order initial) (initial.indices 91010)) ≤ bits (prepared initial) := by
    rw [prepared_order]
    change NLALocalIterationRootMatchingPrecision.request (order initial)
        (exponent (order initial) (initial.indices 91010)) ≤
      (NLANaturalIndexCode.run assignments {initial with pc:=0}).indices 4500
    rw [(values {initial with pc:=0}).2]
    exact request_dominated _ _
  have hN : (order (prepared initial):ℝ) ≤
      (2:ℝ)^exponent (order initial) (initial.indices 91010) := by
    rw [prepared_order]
    exact dimension_dyadic_bound _ _ (by have:=hGeometry.dimension;omega)
  exact hResult.matched_accuracy (prepared_stored initial hGeometry) _ H hH hN hCap hb

end NLALocalIterationImplicitReference
end
