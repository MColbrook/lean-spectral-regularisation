module

public import SpectralRegularisation.Implementation.GeneralRectangularProductRootWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationRectangularReferencePadding
open DeterministicSpectralRegularisation NLAPolynomialDegree
open scoped BigOperators

def wordMatrix (rows cols pointer : ℕ) (memory : ℕ → ℝ) :
    Matrix (Fin rows) (Fin cols) ℂ :=
  fun i j => readComplex memory pointer (i.val*cols+j.val)

def zeroExtend {rows cols newRows newCols : ℕ}
    (A : Matrix (Fin rows) (Fin cols) ℂ) : Matrix (Fin newRows) (Fin newCols) ℂ :=
  fun i j => if hi : i.val < rows then
    if hj : j.val < cols then A ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0 else 0

def rank (s : MachineState) : ℕ := max (s.indices 1) (s.indices 2)
def arenaEnd (s : MachineState) : ℕ :=
  s.indices 31+2*(rank s*rank s)+4*(s.indices 0*rank s)

end NLALocalIterationRectangularReferencePadding
end
