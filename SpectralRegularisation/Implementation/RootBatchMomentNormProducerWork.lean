module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentEndpointWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentCorollariesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLAPolynomialDegree NLALocalIterationMixedMomentContraction
open scoped BigOperators

def momentCoefficients (s : MachineState) (t : Fin (s.indices 0)) (j : Fin (s.indices 1)) : ℂ :=
  readComplex s.memory (s.indices 15) (s.indices 1*t.val+j.val)

def momentEntries (s : MachineState) (t : Fin (s.indices 0)) (j l : Fin (s.indices 1)) : ℂ :=
  readComplex s.memory (s.indices 16) ((s.indices 1*s.indices 1)*t.val+s.indices 1*j.val+l.val)

/-- Convert entrywise accuracy of the stored moments into a relative error for
the norm words actually emitted by the mixed-moment evaluator. The evaluator
and Gram-contraction estimate are reused from LocalIterationMixedMoment. -/
theorem moment_norm_words {k d : ℕ} (a : MachineState) (pc : a.pc=0)
    (coefSpan : a.indices 15+2*(a.indices 0*a.indices 1)≤a.indices 31)
    (gramSpan : a.indices 16+2*(a.indices 0*(a.indices 1*a.indices 1))≤a.indices 31)
    (R : Fin (a.indices 0) → Fin k → Fin d → ℂ)
    (F : Fin (a.indices 0) → Fin d → Fin (a.indices 1) → ℂ)
    (ε : Fin (a.indices 0) → ℝ) (εpos : ∀ t,0≤ε t)
    (entries : ∀ t j l,‖momentEntries a t j l-gramMoment (R t) (F t) j l‖≤ε t)
    (accuracy : ∀ t, ε t*(∑ j,‖momentCoefficients a t j‖)^2 ≤
      vectorSquare (synthesizedVector (R t) (F t) (momentCoefficients a t))/20) :
    ∃ (ticks : ℕ) (f : MachineState),
      execute NLALocalIterationMixedMomentProgram.evaluatorProgram ticks a=some f ∧
      Halted NLALocalIterationMixedMomentProgram.evaluatorProgram f ∧
      ticks≤1000*(a.indices 0+1)*(a.indices 1+1)^2 ∧ f.indices 15=a.indices 31 ∧
      f.indices 31=a.indices 31+2*a.indices 0+4*a.indices 1+2 ∧
      (∀ t : Fin (a.indices 0),
        let N:=vectorSquare (synthesizedVector (R t) (F t) (momentCoefficients a t))
        abs (f.memory (f.indices 15+2*t.val)-N) ≤ N/20 ∧ f.memory (f.indices 15+2*t.val+1)=0) ∧
      (∀ i : ℕ, (i < a.indices 31 ∨ f.indices 31 ≤ i) → f.memory i=a.memory i) := by
  obtain ⟨ticks,f,ex,hx,ct,h⟩:=NLALocalIterationMixedMomentExecution.evaluatorProgram_correct a pc coefSpan gramSpan
  refine ⟨ticks,f,ex,hx,ct.trans (NLALocalIterationMixedMomentGeometry.clock_quadratic _ _),h.output,?_,?_,h.memory⟩
  · rw [h.frontier]; exact (NLALocalIterationMixedMomentGeometry.layout _ _ _).2.2.2.2
  · intro t N
    have err:=gram_moment_error (R t) (F t) (momentEntries a t) (momentCoefficients a t) (ε t) (εpos t) (entries t)
    have relative := err.trans (accuracy t)
    change |(rawForm a t).re - N|≤N/20 at relative
    have written:=h.values t
    have realWord:=congrArg Complex.re written
    have imagWord:=congrArg Complex.im written
    change f.memory (f.indices 15+2*t.val)=(rawForm a t).re at realWord
    change f.memory (f.indices 15+2*t.val+1)=0 at imagWord
    exact ⟨realWord ▸ relative,imagWord⟩

end NLARootBatch
end
