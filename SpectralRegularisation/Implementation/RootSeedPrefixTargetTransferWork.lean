module

public import SpectralRegularisation.Implementation.RootSeedPrefixTargetDataWork

@[expose] public section

/-! Permanent target/source words survive later fresh-prefix allocations.
The assigned-matrix equality is transported across dimensions explicitly. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixTargetData
open Polynomial Matrix DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootSeedKrylovWordBridge NLARootSeedRowUpdateMachine NLARootSeedTargetProductProgram
open scoped Matrix.Norms.L2Operator

theorem matrix_error_resize (m n left right : ℕ) (hmn : m=n)
    (a b : ℕ → ℝ) (bound : ℝ)
    (h : ‖matrixWords m left a-matrixWords m right b‖ ≤ bound) :
    ‖matrixWords n left a-matrixWords n right b‖ ≤ bound := by
  subst n
  exact h

theorem Data.transfer {source initial final : MachineState} (h : Data source initial) (hf : Frame initial final) :
    Data source final := by
  have h0 := hf.indices 0 (by unfold StableIndex;omega)
  have h34 := hf.indices 34 (by unfold StableIndex;omega)
  have h16 := hf.indices 16 (by unfold StableIndex;omega)
  have h50 := hf.indices 91050 (by unfold StableIndex;omega)
  have h51 := hf.indices 91051 (by unfold StableIndex;omega)
  have hn := h.dimension
  have hNodes : initial.indices 91051+2*initial.indices 0 ≤ initial.indices 31 := by rw [h.dimension];exact h.nodes_end
  have hPoly := target_poly_transfer hf hNodes
  have hSource := h.coefficient_data.prefix_transfer h0 h16
    (hf.indices 26 (by unfold StableIndex;omega)) (hf.indices 29 (by unfold StableIndex;omega))
    (hf.indices 30 (by unfold StableIndex;omega)) hf.frontier hf.memory_prefix
  have hOld : matrixWords (initial.indices 0) (initial.indices 16) final.memory=
      matrixWords (initial.indices 0) (initial.indices 16) initial.memory :=
    NLARootSeedInverseMachine.matrix_below _ _ _ initial final h.coefficient_data.h_end hf.memory_prefix
  have hNew : matrixWords (initial.indices 0) (initial.indices 34) final.memory=
      matrixWords (initial.indices 0) (initial.indices 34) initial.memory :=
    NLARootSeedInverseMachine.matrix_below _ _ _ initial final h.h_end hf.memory_prefix
  have hNode (j : Fin (source.indices 0)) : readComplex final.memory (final.indices 91051) j=
      readComplex initial.memory (initial.indices 91051) j := by
    rw [h51]
    exact word_prefix _ _ _ initial.memory final.memory h.nodes_end hf.memory_prefix j.val j.is_lt
  refine {
    dimension:=h0.trans h.dimension,
    cachedDimension:=(hf.indices 91000 (by unfold StableIndex;omega)).trans h.cachedDimension,
    level:=(hf.indices 91010 (by unfold StableIndex;omega)).trans h.level,
    precision:=(hf.indices 4500 (by unfold StableIndex;omega)).trans h.precision,
    savedDelta:=hf.delta.trans h.savedDelta,metadata:=?_,coefficient_data:=hSource,
    h_end:=?_,f_end:=?_,nodes_end:=?_,frontier:=h.frontier.trans hf.frontier,
    memory_prefix:=?_,monic:=?_,degree:=?_,coefficients:=?_,node_norm:=?_,
    node_strictMono:=?_,node_injective:=?_,assigned:=?_,row_error:=?_}
  · intro i hi hj
    exact (hf.indices i (by unfold StableIndex;omega)).trans (h.metadata i hi hj)
  · rw [h34,h0]
    exact h.h_end.trans hf.frontier
  · rw [h50,h0]
    exact h.f_end.trans hf.frontier
  · rw [h51]
    exact h.nodes_end.trans hf.frontier
  · intro a ha
    exact (hf.memory_prefix a (lt_of_lt_of_le ha h.frontier)).trans (h.memory_prefix a ha)
  · rw [hPoly];exact h.monic
  · rw [hPoly,h0];exact h.degree
  · intro j hj
    rw [h50,hPoly,word_prefix _ _ _ initial.memory final.memory h.f_end hf.memory_prefix j (by omega)]
    exact h.coefficients j (by omega)
  · intro j
    rw [hNode j];exact h.node_norm j
  · intro i j hij
    change (readComplex final.memory (final.indices 91051) i).re < (readComplex final.memory (final.indices 91051) j).re
    rw [hNode i,hNode j];exact h.node_strictMono hij
  · intro i j hij
    change readComplex final.memory (final.indices 91051) i=readComplex final.memory (final.indices 91051) j at hij
    rw [hNode i,hNode j] at hij
    exact h.node_injective hij
  · have ha : matrixWords (initial.indices 0) (final.indices 34) final.memory=
        NLARootSeedPoleAssignment.assignedRowMatrix (matrixWords (initial.indices 0) (final.indices 16) final.memory)
          (lt_of_lt_of_le (by decide : 0 < 2) h.coefficient_data.dimension)
          (NLARootSeedRowInterpolation.correctionRow (matrixWords (initial.indices 0) (final.indices 16) final.memory)
            (targetPolynomial final)) := by
      rw [h34,h16,hOld,hNew,hPoly]
      exact h.assigned
    exact NLARootSeedTargetRowMeaning.assigned_dimension_transfer _ _ _ _ h0.symm final.memory _ _ _ ha
  · rw [h34,←hn,hNew]
    exact matrix_error_resize _ _ _ _ hn.symm _ _ _ h.row_error

theorem frame_f {initial final : MachineState} (h : NLASeedEigenvectorDirect.Result initial final) : Frame initial final := by
  constructor
  · intro i hi
    rcases hi with hi|hi|hi|hi|hi|hi|hi|hi
    · subst i;exact h.dimension
    · subst i;exact h.metadata 34 (by decide) (by decide) (by decide)
    · subst i;exact h.bits
    · exact h.metadata i hi.1 (by omega) (by omega)
    all_goals subst i;exact h.high_indices _ (by decide) (Or.inl (by decide)) (by decide) (by decide)
  · exact h.real_frame 90000 (by decide)
  · exact h.prefix
  · exact h.frontier_mono

end NLARootSeedPrefixTargetData
end
