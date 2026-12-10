module

public import SpectralRegularisation.Implementation.SeedOriginalCompleteCertificateWork
public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationBoundsWork

@[expose] public section

/-! The executed column normalization preserves every original physical seed
certificate field. The actual B, nodes, original X/Y and original paper H
remain available in the same heap, with the larger executed frontier. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedNormalizedOld
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLASeedOriginalCompleteCertificate NLARootSeedColumnNormalization
open scoped Matrix.Norms.L2Operator

theorem frontier_mono {seed final : MachineState} (h : Result seed final) :
    seed.indices 31 ≤ final.indices 31 := by
  rw [h.frontier,h.end_pointer]
  omega

theorem old_pointer {seed final : MachineState} (h : Result seed final)
    (pointer : ℕ) (hLow : 91081 ≤ pointer) (hHigh : pointer ≤ 91086) :
    final.indices pointer=seed.indices pointer := by
  apply h.high_indices pointer (by omega) (Or.inl (by omega)) <;> omega

theorem old_matrix {raw seed final : MachineState} (c : Certificate raw seed)
    (h : Result seed final) (pointer : ℕ)
    (hPointer : pointer=91082 ∨ pointer=91083 ∨ pointer=91084 ∨ pointer=91085 ∨ pointer=91086) :
    physicalMatrix raw final pointer=physicalMatrix raw seed pointer := by
  have hLow : 91081 ≤ pointer := by rcases hPointer with rfl|rfl|rfl|rfl|rfl <;> decide
  have hHigh : pointer ≤ 91086 := by rcases hPointer with rfl|rfl|rfl|rfl|rfl <;> decide
  unfold physicalMatrix
  rw [old_pointer h pointer hLow hHigh]
  apply NLARootSeedTriangularViews.readMatrix_prefix_eq _ _ (seed.indices 31)
  · simpa only [c.dimension] using c.matrix_spans pointer hPointer
  · intro address ha
    exact h.memory address (Or.inl ha)

theorem old_nodes {raw seed final : MachineState} (c : Certificate raw seed)
    (h : Result seed final) : nodeValue raw final=nodeValue raw seed := by
  funext j
  unfold nodeValue
  rw [old_pointer h 91081 (by decide) (by decide)]
  apply NLARootSeedPrefixTargetData.word_prefix (raw.indices 0) _ (seed.indices 31)
  · simpa only [c.dimension] using c.nodes_span
  · intro address ha
    exact h.memory address (Or.inl ha)
  · exact j.is_lt

theorem original_certificate {raw seed final : MachineState} (c : Certificate raw seed)
    (h : Result seed final) : Certificate raw final := by
  have hm := old_matrix c h
  have hv := old_nodes c h
  have hFront := frontier_mono h
  have hx := hm 91084 (Or.inr (Or.inr (Or.inl rfl)))
  have hy := hm 91085 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hb := hm 91086 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  refine {
    dimension:=h.dimension.trans c.dimension
    cached_dimension:=?_
    level:=?_
    precision:=h.bits.trans c.precision
    saved_delta:=(h.reals 90000 (by decide)).trans c.saved_delta
    matrix_spans:=?_
    nodes_span:=?_
    inverse:=by simpa only [hx,hy] using c.inverse
    diagonalization:=by simpa only [hx,hy,hb,hv] using c.diagonalization
    error:=by simpa only [hb] using c.error
    norm:=by simpa only [hb] using c.norm
    simple:=by simpa only [hb] using c.simple
    positive_gap:=by simpa only [hb] using c.positive_gap
    gap:=by simpa only [hb] using c.gap
    node_gap:=by simpa only [hv] using c.node_gap
    node_norm:=by simpa only [hv] using c.node_norm
    inverse_node_gap:=by simpa only [hv] using c.inverse_node_gap
    condition:=by simpa only [hx,hy] using c.condition
    raw_condition:=by simpa only [hx,hy] using c.raw_condition
    individual_norms:=by simpa only [hx,hy] using c.individual_norms
    basis_condition:=by simpa only [hb] using c.basis_condition
    envelope:=c.envelope }
  · exact (h.high_indices 91000 (by decide) (Or.inl (by decide))
      (by decide) (by decide) (by decide) (by decide)).trans c.cached_dimension
  · exact (h.high_indices 91010 (by decide) (Or.inl (by decide))
      (by decide) (by decide) (by decide) (by decide)).trans c.level
  · intro pointer hPointer
    have hLow : 91081 ≤ pointer := by rcases hPointer with rfl|rfl|rfl|rfl|rfl <;> decide
    have hHigh : pointer ≤ 91086 := by rcases hPointer with rfl|rfl|rfl|rfl|rfl <;> decide
    rw [h.dimension,old_pointer h pointer hLow hHigh]
    exact (c.matrix_spans pointer hPointer).trans hFront
  · rw [h.dimension,old_pointer h 91081 (by decide) (by decide)]
    exact c.nodes_span.trans hFront

end NLARootSeedNormalizedOld
end
