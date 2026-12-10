module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentExecutionWork

@[expose] public section

/-! Literal approved raw consumer interface; no moment accuracy or norm
value is supplied to the fixed actual program. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentContraction
open DeterministicSpectralRegularisation NLAPolynomialDegree

theorem exists_fixed_evaluator : ∃ (program : Program) (C : ℕ),0<C ∧
    ∀ initial : MachineState,initial.pc=0 →
      initial.indices 15+2*(initial.indices 0*initial.indices 1) ≤ initial.indices 31 →
      initial.indices 16+2*(initial.indices 0*(initial.indices 1*initial.indices 1)) ≤ initial.indices 31 →
      ∃ ticks final,execute program ticks initial=some final ∧ Halted program final ∧
        ticks ≤ C*(initial.indices 0+1)*(initial.indices 1+1)^2 ∧
        final.indices 0=initial.indices 0 ∧ final.indices 1=initial.indices 1 ∧
        final.indices 4500=initial.indices 4500 ∧ final.indices 15=initial.indices 31 ∧
        final.indices 116010=initial.indices 15 ∧ final.indices 116011=initial.indices 16 ∧
        final.indices 31=initial.indices 31+2*initial.indices 0+4*initial.indices 1+2 ∧
        (∀ t : Fin (initial.indices 0),readComplex final.memory (final.indices 15) t.val=
          ((rawForm initial t).re:ℂ)) ∧
        (∀ i,18 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i) ∧
        (∀ i,47200 ≤ i → (i<116000 ∨ 116200 ≤ i) → final.indices i=initial.indices i) ∧
        (∀ i,83 ≤ i → final.registers i=initial.registers i) ∧
        (∀ a : ℕ,a < initial.indices 31 ∨ final.indices 31 ≤ a →
          final.memory a=initial.memory a) := by
  refine ⟨NLALocalIterationMixedMomentProgram.evaluatorProgram,1000,by decide,?_⟩
  intro initial hpc hC hG
  obtain ⟨ticks,final,he,hh,ht,h⟩:=
    NLALocalIterationMixedMomentExecution.evaluatorProgram_correct initial hpc hC hG
  refine ⟨ticks,final,he,hh,ht.trans (NLALocalIterationMixedMomentGeometry.clock_quadratic _ _),
    h.targets,h.features,h.bits,h.output,h.coefficients,h.moments,?_,h.values,
    h.metadata,h.indices,h.registers,h.memory⟩
  rw [h.frontier]
  exact (NLALocalIterationMixedMomentGeometry.layout _ _ _).2.2.2.2

end NLALocalIterationMixedMomentContraction
end
