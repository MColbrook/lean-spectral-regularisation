module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentDataWork

@[expose] public section

/-! Literal raw paired-word quadratic form from the reviewed interface. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentContraction
open DeterministicSpectralRegularisation NLAPolynomialDegree
open scoped BigOperators

def rawForm (initial : MachineState) (t : Fin (initial.indices 0)) : ℂ :=
  ∑ j : Fin (initial.indices 1), ∑ l : Fin (initial.indices 1),
    star (readComplex initial.memory (initial.indices 15) (initial.indices 1*t.val+j.val))*
    readComplex initial.memory (initial.indices 16)
      ((initial.indices 1*initial.indices 1)*t.val+initial.indices 1*j.val+l.val)*
    readComplex initial.memory (initial.indices 15) (initial.indices 1*t.val+l.val)

end NLALocalIterationMixedMomentContraction
end
