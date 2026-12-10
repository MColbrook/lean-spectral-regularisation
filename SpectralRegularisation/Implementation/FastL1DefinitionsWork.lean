module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorDefinitionsWork

@[expose] public section

/-! Exact raw nearest-l1 definitions from the independently approved
75-line interface. No sorting/tree certificate is part of these inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1Nearest
open DeterministicSpectralRegularisation NLAPolynomialDegree

def distance (memory : ℕ → ℝ) (nodes i j : ℕ) : ℝ :=
  |(readComplex memory nodes i).re-(readComplex memory nodes j).re|+
    |(readComplex memory nodes i).im-(readComplex memory nodes j).im|

def gap (n : ℕ) (memory : ℕ → ℝ) (nodes i : ℕ) : ℝ :=
  (List.range n).foldl
    (fun best j=>if j=i then best else min best (distance memory nodes i j))
    (distance memory nodes i (NLAIndividualReferenceSelector.firstOther i))

end NLAFastL1Nearest
end
