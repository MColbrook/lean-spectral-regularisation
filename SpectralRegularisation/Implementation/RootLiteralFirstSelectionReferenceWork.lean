module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionCacheWork

@[expose] public section

/-! Construct the entire current Reference from the actually produced strong
normalized-seed certificate. The dimension/norm rewriting follows the
reviewed RootOldPoleStrongFacts bridge, with attribution; the conclusion is
about the current seed matrix and its actual normalized inverse basis.
No old-pole perturbation, source-eigensystem oracle or selected direction
is used. Every pointer is read from the executed cache's exact equations. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

theorem cached_matrix (n : ℕ) (s : MachineState) (d pointer : ℕ)
    (h : (d,pointer)∈cacheMap) :
    matrix n (cached s) d=readMatrix s.memory (s.indices pointer) n := by
  unfold matrix
  rw [(setters_memory_reals s).1,cache_values s d pointer h]

theorem cached_nodes (raw s : MachineState) :
    nodes (raw.indices 0) (cached s)=NLASeedOriginalCompleteCertificate.nodeValue raw s := by
  funext i
  unfold nodes
  rw [(setters_memory_reals s).1,cache_values s 120004 91081 (by simp [cacheMap])]
  rfl

theorem reference_of_strong {raw seed normalized : MachineState}
    (c : NLARootSeedNormalizedStrong.Certificate raw seed normalized)
    (p : Parameters) (hn : p.n=raw.indices 0) (hd : p.delta=raw.registers 89)
    (hH : H p=NLASeedOriginalCompleteCertificate.paperH raw) :
    Reference (raw.indices 0) (NLARootSeedInitializedMachine.inputMatrix raw)
      (raw.registers 89) p (cached normalized) := by
  have old:=c.normalized.original
  have h31 : (cached normalized).indices 31=normalized.indices 31 :=
    cache_frame normalized 31 (by decide) (by decide) (Or.inl (by decide))
  have hB : matrix (raw.indices 0) (cached normalized) 120001=
      NLASeedOriginalCompleteCertificate.physicalMatrix raw normalized 91086 :=
    cached_matrix _ _ _ _ (by simp [cacheMap])
  have hX : matrix (raw.indices 0) (cached normalized) 120002=
      readMatrix normalized.memory (normalized.indices 91088) (raw.indices 0) :=
    cached_matrix _ _ _ _ (by simp [cacheMap])
  have hW : matrix (raw.indices 0) (cached normalized) 120003=
      readMatrix normalized.memory (normalized.indices 91089) (raw.indices 0) :=
    cached_matrix _ _ _ _ (by simp [cacheMap])
  have hNodes:=cached_nodes raw normalized
  have hInv:=c.normalized.normalized_inverse
  have hDiag:=c.normalized.normalized_diagonalization
  have hCondition:=c.normalized.normalized_condition
  have hIndividual:=c.normalized.normalized_individual
  unfold NLARootSeedNormalizedCertificate.matrix at hInv hDiag hCondition hIndividual
  unfold NLARootSeedNormalizedCertificate.nodes at hDiag
  rw [old.dimension] at hInv hDiag hCondition hIndividual
  have hBSpan:=old.matrix_spans 91086 (by decide)
  have hXSpan:=c.normalized.normalized_spans 91088 (by decide)
  have hWSpan:=c.normalized.normalized_spans 91089 (by decide)
  have hNodeSpan:=old.nodes_span
  rw [old.dimension] at hBSpan hXSpan hWSpan hNodeSpan
  have hWindow:=c.normalized.column_window
  rw [old.dimension] at hWindow
  refine {
    dimension:=(cache_frame normalized 0 (by decide) (by decide) (Or.inl (by decide))).trans old.dimension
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
    envelope:=?_ }
  · rw [cache_values normalized 120001 91086 (by simp [cacheMap]),h31]
    exact hBSpan
  · rw [cache_values normalized 120002 91088 (by simp [cacheMap]),h31]
    exact hXSpan
  · rw [cache_values normalized 120003 91089 (by simp [cacheMap]),h31]
    exact hWSpan
  · rw [cache_values normalized 120004 91081 (by simp [cacheMap]),h31]
    exact hNodeSpan
  · rw [hX,hW]
    exact hInv
  · rw [hB,hX,hW,hNodes]
    exact hDiag
  · rw [hB]
    exact old.error
  · rw [hB]
    exact old.norm
  · rw [hB]
    exact old.simple
  · rw [hB]
    exact old.gap
  · rw [hNodes]
    exact old.node_gap
  · rw [hNodes]
    exact old.node_norm
  · intro i j he
    by_contra hij
    have hGap:=old.node_gap i j hij
    rw [←hNodes,he,sub_self,norm_zero] at hGap
    have hnp : (0:ℝ)<raw.indices 0 := by
      have hNat : 0<raw.indices 0 := by have:=p.order;omega
      exact_mod_cast hNat
    have hdp : 0<raw.registers 89 := by rw [←hd];exact p.delta_positive
    have hpos : 0<raw.registers 89/(8*(raw.indices 0:ℝ)) := div_pos hdp (by positivity)
    linarith
  · rw [hNodes,hH]
    exact old.inverse_node_gap
  · rw [hX,hW,hH]
    exact hCondition
  · rw [hX,hW,hH]
    exact hIndividual
  · intro i
    rw [cache_values normalized 120002 91088 (by simp [cacheMap]),(setters_memory_reals normalized).1]
    exact hWindow i
  · rw [hH]
    exact old.envelope

end NLARootLiteralFirstSelection
end
