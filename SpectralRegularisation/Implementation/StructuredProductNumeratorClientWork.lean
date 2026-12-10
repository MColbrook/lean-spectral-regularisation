module

public import SpectralRegularisation.Implementation.StructuredProductNumeratorRootWork

@[expose] public section

noncomputable section
namespace NLAStructuredProductNumeratorClient
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStructuredProductNumeratorProgram NLAStructuredProductNumeratorRoot

theorem product_displacement {n w : ℕ} (D1 D2 D3 A B : Matrix (Fin n) (Fin n) ℂ)
    (UA UB : Matrix (Fin n) (Fin w) ℂ) (VA VB : Matrix (Fin w) (Fin n) ℂ)
    (hA : D1*A-A*D2 = UA*VA) (hB : D2*B-B*D3 = UB*VB) :
    D1*(A*B)-(A*B)*D3 = UA*(VA*B)+(A*UB)*VB := by
  calc
    _ = (D1*A-A*D2)*B+A*(D2*B-B*D3) := by
      simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
      abel
    _ = _ := by rw [hA,hB];simp only [Matrix.mul_assoc]

/-- Original stored displacement relations identify the computed numerator
with the true displacement of A*B; no prepared product is supplied. -/
theorem numeratorProgram_product_displacement {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (hp : s.pc = 0) (h : Inputs d s)
    (D1 D2 D3 : Matrix (Fin d.n) (Fin d.n) ℂ)
    (hA : D1*readRect s.memory d.a d.n d.n-readRect s.memory d.a d.n d.n*D2 =
      readRect s.memory d.ua d.n d.w*readRect s.memory d.va d.w d.n)
    (hB : D2*readRect s.memory d.b d.n d.n-readRect s.memory d.b d.n d.n*D3 =
      readRect s.memory d.ub d.n d.w*readRect s.memory d.vb d.w d.n) :
    ∃ ticks final, execute (numeratorProgram scheme) ticks s = some final ∧ Halted (numeratorProgram scheme) final ∧
      ticks ≤ numeratorClock q R d ∧
      readRect final.memory d.output d.n d.n =
        D1*(readRect s.memory d.a d.n d.n*readRect s.memory d.b d.n d.n)-
          (readRect s.memory d.a d.n d.n*readRect s.memory d.b d.n d.n)*D3 ∧
      (∀ x, (x < d.output ∨ d.output+squareWords d ≤ x) →
        (x < freshBase d ∨ workspaceEnd q R d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 3100 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,final,he,hh,hpc,ht,hValue,hCache,hm,hi,hr⟩ := numeratorProgram_correct scheme hq d s hp h
  refine ⟨t,final,he,hh,ht,?_,hm,hi,hr⟩
  rw [hValue,product_displacement D1 D2 D3 _ _ _ _ _ _ hA hB]

end NLAStructuredProductNumeratorClient
