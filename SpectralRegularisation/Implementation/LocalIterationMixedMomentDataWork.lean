module

public import SpectralRegularisation.Implementation.GeneralRectangularProductRootWork

@[expose] public section

/-! Literal finite definitions from the reviewed mixed-moment interface. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentContraction
open scoped BigOperators

def transformedFeature {k d m : ℕ} (R : Fin k → Fin d → ℂ)
    (F : Fin d → Fin m → ℂ) (a : Fin k) (j : Fin m) : ℂ :=
  ∑ i, R a i*F i j

def gramMoment {k d m : ℕ} (R : Fin k → Fin d → ℂ)
    (F : Fin d → Fin m → ℂ) (j l : Fin m) : ℂ :=
  ∑ a, star (transformedFeature R F a j)*transformedFeature R F a l

def quadraticForm {m : ℕ} (M : Fin m → Fin m → ℂ) (c : Fin m → ℂ) : ℂ :=
  ∑ j, ∑ l, star (c j)*M j l*c l

def synthesizedVector {k d m : ℕ} (R : Fin k → Fin d → ℂ)
    (F : Fin d → Fin m → ℂ) (c : Fin m → ℂ) (a : Fin k) : ℂ :=
  ∑ j, transformedFeature R F a j*c j

def vectorSquare {k : ℕ} (v : Fin k → ℂ) : ℝ :=
  ∑ a, Complex.normSq (v a)

end NLALocalIterationMixedMomentContraction
end
