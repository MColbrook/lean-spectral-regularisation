module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionDataWork

@[expose] public section

/-! Exact old-prefix transport of the entire current reference.
The matrix-prefix and matrix-column readback lemmas are reused with
attribution from the checked seed word bridges. A larger frontier alone
does not imply memory preservation: the actual prefix is an explicit
intermediate premise, later produced by the statistics/selector kernels. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
open scoped Matrix.Norms.L2Operator

theorem Reference.transfer {n : ℕ} {A : CMatrix n} {delta : ℝ}
    {p : NLARootLocalStagePotential.Parameters} {old new : MachineState}
    (h : Reference n A delta p old)
    (hi : ∀ i : ℕ,i∈[0,120001,120002,120003,120004] → new.indices i=old.indices i)
    (hF : old.indices 31 ≤ new.indices 31)
    (hm : ∀ a : ℕ,a<old.indices 31 → new.memory a=old.memory a) :
    Reference n A delta p new := by
  have h0:=hi 0 (by decide)
  have h1:=hi 120001 (by decide)
  have h2:=hi 120002 (by decide)
  have h3:=hi 120003 (by decide)
  have h4:=hi 120004 (by decide)
  have hMat (d : ℕ) (hd : new.indices d=old.indices d)
      (hSpan : old.indices d+2*(n*n) ≤ old.indices 31) : matrix n new d=matrix n old d := by
    unfold matrix
    rw [hd]
    exact NLASeedEigenvectorDirectMeaning.matrix_prefix n (old.indices d) (old.indices 31)
      old.memory new.memory hSpan hm
  have hB:=hMat 120001 h1 h.b_span
  have hX:=hMat 120002 h2 h.x_span
  have hW:=hMat 120003 h3 h.w_span
  have hNodes : nodes n new=nodes n old := by
    funext i
    unfold nodes
    rw [h4]
    apply Complex.ext
    · exact hm _ (by have:=i.isLt;have:=h.nodes_span;omega)
    · exact hm _ (by have:=i.isLt;have:=h.nodes_span;omega)
  have hColumns (i : Fin n) :
      NLARootSeedPhysicalGramVector.matrixColumn n (new.indices 120002) new.memory i=
        NLARootSeedPhysicalGramVector.matrixColumn n (old.indices 120002) old.memory i := by
    have hx:=hX
    unfold matrix at hx
    simpa only [NLASeedEigenvectorGramBridge.matrixColumn_eq_readMatrix] using
      congrArg (fun M : CMatrix n=>WithLp.toLp 2 (fun k : Fin n=>M k i)) hx
  refine {
    dimension:=h0.trans h.dimension
    b_span:=?_
    x_span:=?_
    w_span:=?_
    nodes_span:=?_
    inverse:=?_
    diagonalization:=?_
    error:=?_
    norm:=?_
    simple:=?_
    gap:=?_
    node_gap:=?_
    node_norm:=?_
    injective:=?_
    inverse_node_gap:=?_
    condition:=?_
    individual:=?_
    column_window:=?_
    envelope:=h.envelope }
  · rw [h1]
    exact h.b_span.trans hF
  · rw [h2]
    exact h.x_span.trans hF
  · rw [h3]
    exact h.w_span.trans hF
  · rw [h4]
    exact h.nodes_span.trans hF
  · rw [hX,hW]
    exact h.inverse
  · rw [hB,hX,hW,hNodes]
    exact h.diagonalization
  · rw [hB]
    exact h.error
  · rw [hB]
    exact h.norm
  · rw [hB]
    exact h.simple
  · rw [hB]
    exact h.gap
  · rw [hNodes]
    exact h.node_gap
  · rw [hNodes]
    exact h.node_norm
  · rw [hNodes]
    exact h.injective
  · rw [hNodes]
    exact h.inverse_node_gap
  · rw [hX,hW]
    exact h.condition
  · rw [hX,hW]
    exact h.individual
  · intro i
    rw [hColumns]
    exact h.column_window i

end NLARootLiteralFirstSelection
end
