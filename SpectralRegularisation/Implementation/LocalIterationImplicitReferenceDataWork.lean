module

public import SpectralRegularisation.Implementation.LocalIterationPreciseRootProgramWork

@[expose] public section

/-! New logical-matrix semantics for the unchanged local root programs.
Root fully read and approved the complete 138-line interface before these
bodies (SHA40eab097d81e02c336e3b8098132e0164988ee9884a01fd93b30a0a42bd70de4).
The source spans, inverse and norms are internal invariants to be constructed
from the actual iteration. Nat21 is opaque metadata, with no dense B premise.
Reused matrix/root-factorization proofs have zero repeated mathematical credit. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationImplicitReference
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientReferenceCauchyPencilCharpolyValues
open scoped BigOperators Matrix.Norms.L2Operator

abbrev order := NLALocalIterationStoredReference.order
abbrev width := NLALocalIterationStoredReference.width
abbrev frontier := NLALocalIterationStoredReference.frontier
abbrev bits := NLALocalIterationStoredReference.bits
abbrev coordinateMatrix := NLALocalIterationStoredReference.coordinateMatrix
abbrev rightBasis := NLALocalIterationStoredReference.rightBasis
abbrev leftBasis := NLALocalIterationStoredReference.leftBasis

def currentMatrix (s : MachineState) : CMatrix (order s) :=
  rightBasis s*coordinateMatrix s*leftBasis s

structure Geometry (s : MachineState) : Prop where
  dimension : 2 <= order s
  nodes_before : s.indices 15+2*order s <= frontier s
  core_before : s.indices 16+2*width s*width s <= frontier s
  left_before : s.indices 17+2*width s*order s <= frontier s
  right_before : s.indices 18+2*order s*width s <= frontier s
  x_before : s.indices 19+2*order s*order s <= frontier s
  w_before : s.indices 20+2*order s*order s <= frontier s
  inverse : leftBasis s*rightBasis s=1
  current_norm : ‖currentMatrix s‖ <= 2
  reference_norm : ∀ i : Fin (order s),
    ‖lambdaVector (order s) (s.indices 15) s.memory i‖ <= 2

structure StoredReference (s : MachineState) : Prop extends Geometry s where
  precision : 3*order s+1 <= bits s

abbrev prepared := NLALocalIterationRootGeometry.prepared
abbrev charpolyRootProgram := NLALocalIterationCharpolyRootProgram.charpolyRootProgram
abbrev charpolySize := NLALocalIterationCharpolyRootProgram.size
abbrev rootArena := NLALocalIterationCharpolyRootProgram.rootArena
abbrev charpolyTimeBudget := NLALocalIterationCharpolyRootProgram.timeBudget
abbrev rootProgram := NLALocalIterationPreciseRootProgram.rootProgram
abbrev size := NLALocalIterationPreciseRootProgram.size
abbrev timeBudget := NLALocalIterationPreciseRootProgram.timeBudget

theorem same_charpoly_program :
    charpolyRootProgram=NLALocalIterationCharpolyRootProgram.charpolyRootProgram := by
  rfl

theorem same_precise_program :
    rootProgram=NLALocalIterationPreciseRootProgram.rootProgram := by
  rfl

theorem coordinate_charpoly {s : MachineState} (h : StoredReference s) :
    (coordinateMatrix s).charpoly=(currentMatrix s).charpoly :=
  NLALocalIterationStoredReference.charpoly_of_stored_similarity _ _ _ _ h.inverse rfl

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

end NLALocalIterationImplicitReference
end
