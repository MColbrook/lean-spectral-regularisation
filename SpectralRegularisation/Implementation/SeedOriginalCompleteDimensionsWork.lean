module

public import SpectralRegularisation.Implementation.SeedOriginalSuffixAlgebraWork

@[expose] public section

/-! Abstract finite-dimension transport for the actual suffix certificates.
The natural dimension is identified once before any concrete machine's
dependent matrix and finite-vector instances are instantiated. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedOriginalCompleteDimensions
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAComplexSelectionMemory
open scoped BigOperators Matrix.Norms.L2Operator

def mat (n : ℕ) (s : MachineState) (slot : ℕ) : CMatrix n :=
  readMatrix s.memory (s.indices slot) n

def value (n : ℕ) (s : MachineState) : Fin n → ℂ :=
  fun i=>word s.memory (s.indices 91081) i.val

structure SuffixFacts (n : ℕ) (boundary final : MachineState) : Prop where
  upper : (mat n final 91082).IsUpperTriangular
  one : ∀ i,mat n final 91082 i i=1
  inverse : mat n final 91083*mat n final 91082=1 ∧ mat n final 91082*mat n final 91083=1
  recurrence : ∀ i j : Fin n,i < j →
    (value n boundary j-mat n boundary 91080 i i)*mat n final 91082 i j=
      ∑ k : Fin n,if i < k then mat n boundary 91080 i k*mat n final 91082 k j else 0
  x : mat n final 91084=mat n boundary 18*mat n boundary 91063*mat n final 91082
  y : mat n final 91085=mat n final 91083*mat n boundary 91064*mat n boundary 17
  b : mat n final 91086=mat n boundary 18*mat n boundary 91063*mat n boundary 91080*
    mat n boundary 91064*mat n boundary 17
  values : value n final=value n boundary

theorem SuffixFacts.resize (m n : ℕ) (hmn : m=n) (boundary final : MachineState)
    (h : SuffixFacts m boundary final) : SuffixFacts n boundary final := by
  cases hmn
  exact h

theorem suffix_facts {iq iR : ℕ} {boundary final : MachineState}
    (h : NLASeedOriginalSuffix.Result iq iR boundary final)
    (hT : boundary.indices 91080+2*(boundary.indices 0*boundary.indices 0) ≤ boundary.indices 31)
    (hV : boundary.indices 91081+2*boundary.indices 0 ≤ boundary.indices 31)
    (hR : boundary.indices 18+2*(boundary.indices 0*boundary.indices 0) ≤ boundary.indices 31)
    (hL : boundary.indices 17+2*(boundary.indices 0*boundary.indices 0) ≤ boundary.indices 31)
    (hU : boundary.indices 91063+2*(boundary.indices 0*boundary.indices 0) ≤ boundary.indices 31)
    (hW : boundary.indices 91064+2*(boundary.indices 0*boundary.indices 0) ≤ boundary.indices 31) :
    SuffixFacts (boundary.indices 0) boundary final := by
  refine ⟨h.upper,h.one,h.physical_inverses,h.recurrence,h.x hR hU,h.y hL hW,h.b hR hL hU hW hT,?_⟩
  funext i
  exact h.values hV i

theorem norm_resize (m n base : ℕ) (hmn : m=n) (memory : ℕ → ℝ) (bound : ℝ)
    (h : ‖readMatrix memory base m‖ ≤ bound) : ‖readMatrix memory base n‖ ≤ bound := by
  cases hmn
  exact h

theorem error_resize (m n left right : ℕ) (hmn : m=n) (a b : ℕ → ℝ) (bound : ℝ)
    (h : ‖readMatrix a left m-readMatrix b right m‖ ≤ bound) :
    ‖readMatrix a left n-readMatrix b right n‖ ≤ bound := by
  cases hmn
  exact h

end NLASeedOriginalCompleteDimensions
end
