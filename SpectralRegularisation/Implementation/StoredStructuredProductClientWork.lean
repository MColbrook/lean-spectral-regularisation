module

public import SpectralRegularisation.Implementation.StoredStructuredProductRootWork
public import SpectralRegularisation.Implementation.StructuredProductNumeratorClientWork

@[expose] public section

noncomputable section
namespace NLAStoredStructuredProductClient
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStoredStructuredProductProgram NLAStoredStructuredProductRoot
  NLAStoredStructuredProductSetup NLAStoredStructuredProductNumeratorCall NLAStoredStructuredProductCompletionCall

theorem productTarget_eq_product (d : Data) (memory : ℕ → ℝ)
    (middle : Matrix (Fin d.n) (Fin d.n) ℂ)
    (hA : Matrix.diagonal (fun i : Fin d.n => NLANodewiseQuotient.complexWord memory (d.nodeA+2*i.val))*
        readRect memory d.a d.n d.n-readRect memory d.a d.n d.n*middle =
      readRect memory d.ua d.n d.w*readRect memory d.va d.w d.n)
    (hB : middle*readRect memory d.b d.n d.n-readRect memory d.b d.n d.n*
        Matrix.diagonal (fun j : Fin d.n => NLANodewiseQuotient.complexWord memory (d.nodeC+2*j.val)) =
      readRect memory d.ub d.n d.w*readRect memory d.vb d.w d.n)
    (hAligned : ∀ i j : Fin d.n, NLANodewiseQuotient.complexWord memory (d.nodeA+2*i.val) =
      NLANodewiseQuotient.complexWord memory (d.nodeC+2*j.val) → i=j) :
    productTarget d memory = readRect memory d.a d.n d.n*readRect memory d.b d.n d.n := by
  have hDisp : Matrix.diagonal (fun i : Fin d.n => NLANodewiseQuotient.complexWord memory (d.nodeA+2*i.val))*
        (readRect memory d.a d.n d.n*readRect memory d.b d.n d.n)-
      (readRect memory d.a d.n d.n*readRect memory d.b d.n d.n)*
        Matrix.diagonal (fun j : Fin d.n => NLANodewiseQuotient.complexWord memory (d.nodeC+2*j.val)) =
      numeratorMatrix d memory := NLAStructuredProductNumeratorClient.product_displacement _ middle _ _ _ _ _ _ _ hA hB
  funext i j
  dsimp only [productTarget]
  by_cases hEq : NLANodewiseQuotient.complexWord memory (d.nodeA+2*i.val) =
      NLANodewiseQuotient.complexWord memory (d.nodeC+2*j.val)
  · rw [if_pos hEq]
    have hij := hAligned i j hEq
    subst j
    rfl
  · rw [if_neg hEq]
    have he := congrArg (fun Q => Q i j) hDisp
    simp only [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal] at he
    rw [←he]
    have hNe := sub_ne_zero.mpr hEq
    field_simp

/-- Full stored structured multiplication. The product diagonal is computed
by the program, not supplied. Aligned overlaps include disjoint endpoints and
one common injective node list. Both original displacements are explicit
mathematical properties of the ordinary input arrays. -/
theorem structuredProductProgram_mul {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (hp : s.pc = 0) (h : Inputs d s) (hSeparated : OutputSeparated d)
    (middle : Matrix (Fin d.n) (Fin d.n) ℂ)
    (hA : Matrix.diagonal (fun i : Fin d.n => NLANodewiseQuotient.complexWord s.memory (d.nodeA+2*i.val))*
        readRect s.memory d.a d.n d.n-readRect s.memory d.a d.n d.n*middle =
      readRect s.memory d.ua d.n d.w*readRect s.memory d.va d.w d.n)
    (hB : middle*readRect s.memory d.b d.n d.n-readRect s.memory d.b d.n d.n*
        Matrix.diagonal (fun j : Fin d.n => NLANodewiseQuotient.complexWord s.memory (d.nodeC+2*j.val)) =
      readRect s.memory d.ub d.n d.w*readRect s.memory d.vb d.w d.n)
    (hAligned : ∀ i j : Fin d.n, NLANodewiseQuotient.complexWord s.memory (d.nodeA+2*i.val) =
      NLANodewiseQuotient.complexWord s.memory (d.nodeC+2*j.val) → i=j) :
    ∃ ticks final, execute (structuredProductProgram scheme) ticks s = some final ∧ Halted (structuredProductProgram scheme) final ∧
      final.pc = programSize (sources scheme) ∧ ticks ≤ productClock q R d ∧
      readRect final.memory d.output d.n d.n = readRect s.memory d.a d.n d.n*readRect s.memory d.b d.n d.n ∧
      Caches d final ∧
      (∀ x, (x < d.output ∨ d.output+squareWords d ≤ x) →
        (x < freshBase d ∨ workspaceEnd q R d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 3600 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,final,he,hh,hpc,ht,hValue,hCache,hm,hi,hr⟩ := structuredProductProgram_correct scheme hq d s hp h hSeparated
  rw [productTarget_eq_product d s.memory middle hA hB hAligned] at hValue
  exact ⟨t,final,he,hh,hpc,ht,hValue,hCache,hm,hi,hr⟩

end NLAStoredStructuredProductClient
