module

public import SpectralRegularisation.Implementation.ThinNodeMaterializeNodeCallWork

@[expose] public section

noncomputable section
namespace NLAThinNodeMaterializeTrace
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAThinNodeMaterializeProgram NLAThinNodeMaterializeSetup
  NLAThinNodeMaterializeThinCall NLAThinNodeMaterializeNodeCall

def quotientMatrix (d : Data) (memory : ℕ → ℝ) : Matrix (Fin d.n) (Fin d.n) ℂ :=
  fun i j => (readRect memory d.u d.n d.w*readRect memory d.v d.w d.n) i j /
    (NLANodewiseQuotient.complexWord memory (d.a+2*i.val)-
      NLANodewiseQuotient.complexWord memory (d.b+2*j.val))

theorem complexWord_low_frame (n base stop i : ℕ) (original final : ℕ → ℝ)
    (hEnd : base+2*n ≤ stop) (hi : i < n)
    (hFrame : ∀ x, x < stop → final x = original x) :
    NLANodewiseQuotient.complexWord final (base+2*i) =
      NLANodewiseQuotient.complexWord original (base+2*i) := by
  apply Complex.ext <;> simp only [NLANodewiseQuotient.complexWord]
  · exact hFrame _ (by omega)
  · exact hFrame _ (by omega)

/-- Complete charged allocation, thin matrix product and nodewise division.
The only semantic premises concern the original stored nodes and output
separation; no product, quotient, table, trace or runtime oracle is supplied. -/
theorem materialize_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (h : Inputs d s)
    (hSeparate : OutputSeparated d) (hApart : NodesApart d s.memory) :
    ∃ ticks final, ChainExecution (sources scheme) s ticks final ∧ ticks ≤ materializeClock q R d ∧
      readRect final.memory d.output d.n d.n = quotientMatrix d s.memory ∧ Caches d final ∧
      (∀ x, (x < d.output ∨ d.output+2*d.n*d.n ≤ x) →
        (x < freshBase d ∨ workspaceEnd q R d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 2150 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ready,hAlloc,hReady,hmReady,hrReady,hiReady⟩ := allocation_trace d s h
  obtain ⟨tp,product,hProductTrace,htProduct,hProduct,hProductCache,hmProduct,hiProduct,hrProduct⟩ :=
    thin_call scheme hq d ready hReady
  rw [hmReady] at hProduct
  have hLow (x : ℕ) (hx : x < freshBase d) : product.memory x = s.memory x :=
    (hmProduct x (Or.inl hx)).trans (congrFun hmReady x)
  have hAWord (i : ℕ) (hi : i < d.n) :
      NLANodewiseQuotient.complexWord product.memory (d.a+2*i) =
        NLANodewiseQuotient.complexWord s.memory (d.a+2*i) :=
    complexWord_low_frame d.n d.a (freshBase d) i s.memory product.memory
      (original_ends_before_fresh d).2.2.1 hi hLow
  have hBWord (i : ℕ) (hi : i < d.n) :
      NLANodewiseQuotient.complexWord product.memory (d.b+2*i) =
        NLANodewiseQuotient.complexWord s.memory (d.b+2*i) :=
    complexWord_low_frame d.n d.b (freshBase d) i s.memory product.memory
      (original_ends_before_fresh d).2.2.2.1 hi hLow
  have hApartProduct : NodesApart d product.memory := by
    intro i hi j hj
    rw [hAWord i hi,hBWord j hj]
    exact hApart i hi j hj
  obtain ⟨tn,final,hNodeTrace,htNode,hValue,hFinal,hmNode,hiNode,hrNode⟩ :=
    node_call d product hProductCache hSeparate hApartProduct
  have hAll := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append hAlloc hProductTrace) hNodeTrace
  refine ⟨17+tp+tn,final,?_,?_,?_,hFinal,?_,?_,?_⟩
  · simpa only [sources,List.cons_append,List.nil_append] using hAll
  · unfold materializeClock
    omega
  · funext i j
    rw [hValue i j,hProduct,hAWord i.val i.isLt,hBWord j.val j.isLt]
    rfl
  · intro x ho hw
    exact (hmNode x ho).trans ((hmProduct x hw).trans (congrFun hmReady x))
  · intro i hi
    exact (hiNode i (by omega)).trans ((hiProduct i (by omega)).trans (hiReady i hi))
  · intro i hi
    exact (hrNode i hi).trans ((hrProduct i (by omega)).trans (congrFun hrReady i))

end NLAThinNodeMaterializeTrace
