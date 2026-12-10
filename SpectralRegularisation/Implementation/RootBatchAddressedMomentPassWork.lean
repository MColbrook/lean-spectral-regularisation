module

public import SpectralRegularisation.Implementation.RootBatchMomentNormProducerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLAPolynomialDegree NLALocalIterationMixedMomentContraction
  NLALocalIterationMixedMomentExecutionData NLALocalIterationMixedMomentProgram NLALocalIterationMixedMomentGeometry

/-- View the paired-word evaluator as a program on two addressed row tables. -/
theorem addressed_moment_pass (n m C G B : ℕ) (a : MachineState) (pc : a.pc=0)
    (hn : a.indices 0=n) (hm : a.indices 1=m) (hc : a.indices 15=C)
    (hg : a.indices 16=G) (hb : a.indices 31=B)
    (cs : C+2*(n*m)≤B) (gs : G+2*(n*(m*m))≤B) :
    ∃ (t : ℕ) (b : MachineState),execute evaluatorProgram t a=some b ∧ Halted evaluatorProgram b ∧
      t≤1000*(n+1)*(m+1)^2 ∧ b.indices 0=n ∧ b.indices 1=m ∧ b.indices 15=B ∧
      b.indices 31=B+2*n+4*m+2 ∧
      (∀ j : ℕ, j < n → readComplex b.memory B j=((rowForm m C G j a.memory).re:ℂ)) ∧
      (∀ i : ℕ, (i < B ∨ b.indices 31 ≤ i) → b.memory i=a.memory i) ∧
      (∀ i : ℕ, (47200 ≤ i) → (i < 116000 ∨ 116200 ≤ i) → b.indices i=a.indices i) ∧
      (∀ i : ℕ, (83 ≤ i) → b.registers i=a.registers i) := by
  subst n m C G B
  obtain ⟨t,b,et,ht,ct,h⟩:=NLALocalIterationMixedMomentExecution.evaluatorProgram_correct a pc cs gs
  refine ⟨t,b,et,ht,ct.trans (clock_quadratic _ _),h.targets,h.features,h.output,?_,?_,h.memory,h.indices,h.registers⟩
  · rw [h.frontier];exact (layout _ _ _).2.2.2.2
  · intro j hj
    have v:=h.values ⟨j,hj⟩
    rw [h.output] at v
    exact v

end NLARootBatch
end
