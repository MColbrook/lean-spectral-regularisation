module

/- Concrete stored representation for a local accelerated invocation.
No exact root list, SourceData, vector/cofactor/accuracy certificate, supplied
polynomial, execution trace or running-time premise is an input. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilCharpolyValuesWork
public import SpectralRegularisation.Implementation.RootSeedNormalizedRootExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLALocalIterationStoredReference
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientReferenceCauchyPencilCharpolyValues
open scoped BigOperators Matrix.Norms.L2Operator

def order (s : MachineState) : ℕ := s.indices 0
def width (s : MachineState) : ℕ := s.indices 1
def frontier (s : MachineState) : ℕ := s.indices 31
def bits (s : MachineState) : ℕ := s.indices 4500

def squareWords (n pointer : ℕ) (memory : ℕ → ℝ) : CMatrix n :=
  fun i j => readComplex memory pointer (i.val*n+j.val)

def coordinateMatrix (s : MachineState) : CMatrix (order s) :=
  representedMatrix (order s) (width s) (s.indices 15) (s.indices 16)
    (s.indices 17) (s.indices 18) s.memory

def rightBasis (s : MachineState) : CMatrix (order s) :=
  squareWords (order s) (s.indices 19) s.memory

def leftBasis (s : MachineState) : CMatrix (order s) :=
  squareWords (order s) (s.indices 20) s.memory

def currentMatrix (s : MachineState) : CMatrix (order s) :=
  squareWords (order s) (s.indices 21) s.memory

/-- These are internal facts about the actual stored iteration state. Their
construction from the preceding executed iteration remains a separate task.
The rank width has no extra restriction in this charpoly/root consumer. -/
structure StoredReference (s : MachineState) : Prop where
  dimension : 2 ≤ order s
  precision : 3*order s+1 ≤ bits s
  nodes_before : s.indices 15+2*order s ≤ frontier s
  core_before : s.indices 16+2*width s*width s ≤ frontier s
  left_before : s.indices 17+2*width s*order s ≤ frontier s
  right_before : s.indices 18+2*order s*width s ≤ frontier s
  x_before : s.indices 19+2*order s*order s ≤ frontier s
  w_before : s.indices 20+2*order s*order s ≤ frontier s
  b_before : s.indices 21+2*order s*order s ≤ frontier s
  inverse : leftBasis s*rightBasis s=1
  represented : currentMatrix s=rightBasis s*coordinateMatrix s*leftBasis s
  current_norm : ‖currentMatrix s‖ ≤ 2
  reference_norm : ∀ i : Fin (order s),‖lambdaVector (order s) (s.indices 15) s.memory i‖ ≤ 2

/-- Attributed to Mathlib's charpoly_mul_comm. Only the actual stored
one-sided inverse and matrix identity are used. -/
theorem charpoly_of_stored_similarity {n : ℕ} (B X W C : CMatrix n)
    (hWX : W*X=1) (hB : B=X*C*W) : C.charpoly=B.charpoly := by
  rw [hB,Matrix.charpoly_mul_comm]
  rw [← Matrix.mul_assoc,hWX,Matrix.one_mul]

theorem coordinate_charpoly {s : MachineState} (h : StoredReference s) :
    (coordinateMatrix s).charpoly=(currentMatrix s).charpoly :=
  charpoly_of_stored_similarity _ _ _ _ h.inverse h.represented

theorem coordinate_root_norm {s : MachineState} (h : StoredReference s)
    (z : ℂ) (hz : (coordinateMatrix s).charpoly.IsRoot z) : ‖z‖ ≤ 2 := by
  have hr : (currentMatrix s).charpoly.IsRoot z := by
    rw [← coordinate_charpoly h]
    exact hz
  exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm _ z hr).trans h.current_norm

/-- True roots are proof-side witnesses derived from the actual matrix
polynomial. No list of them is supplied to the machine or stored invariant. -/
theorem current_factorization (s : MachineState) :
    ∃ μ : Fin (order s) → ℂ,
      (currentMatrix s).charpoly=∏ i,(X-C (μ i)) := by
  exact NLARootConfiguration.exists_monic_root_factorization _
    (Matrix.charpoly_monic _) (by
      simp only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin])

end NLALocalIterationStoredReference
end

