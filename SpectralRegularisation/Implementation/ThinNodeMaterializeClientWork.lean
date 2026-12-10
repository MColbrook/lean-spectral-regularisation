module

public import SpectralRegularisation.Implementation.ThinNodeMaterializeRootWork

@[expose] public section

noncomputable section
namespace NLAThinNodeMaterializeClient
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAThinNodeMaterializeProgram NLAThinNodeMaterializeSetup
  NLAThinNodeMaterializeThinCall NLAThinNodeMaterializeTrace NLAThinNodeMaterializeRoot

theorem quotientMatrix_eq_of_displacement (d : Data) (memory : ℕ → ℝ)
    (M : Matrix (Fin d.n) (Fin d.n) ℂ) (hApart : NodesApart d memory)
    (hDisp : Matrix.diagonal (fun i : Fin d.n => NLANodewiseQuotient.complexWord memory (d.a+2*i.val))*M-
      M*Matrix.diagonal (fun j : Fin d.n => NLANodewiseQuotient.complexWord memory (d.b+2*j.val)) =
        readRect memory d.u d.n d.w*readRect memory d.v d.w d.n) : quotientMatrix d memory = M := by
  funext i j
  exact NLANodewiseMaterializeRoot.displacement_entry _ _ M _ hDisp
    (by intro i j;exact hApart i.val i.isLt j.val j.isLt) i j

/-- The computed quotient is the actual displaced matrix. In particular this
applies to KB/CK using the checked same-width Schur solve identities. The
displacement is mathematical input data, not a runtime matrix-value oracle. -/
theorem materializeProgram_displacement_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (hq : 2 ≤ q) (d : Data) (s : MachineState) (hp : s.pc = 0) (h : Inputs d s)
    (hSeparate : OutputSeparated d) (hApart : NodesApart d s.memory)
    (M : Matrix (Fin d.n) (Fin d.n) ℂ)
    (hDisp : Matrix.diagonal (fun i : Fin d.n => NLANodewiseQuotient.complexWord s.memory (d.a+2*i.val))*M-
      M*Matrix.diagonal (fun j : Fin d.n => NLANodewiseQuotient.complexWord s.memory (d.b+2*j.val)) =
        readRect s.memory d.u d.n d.w*readRect s.memory d.v d.w d.n) :
    ∃ ticks final, execute (materializeProgram scheme) ticks s = some final ∧
      Halted (materializeProgram scheme) final ∧ final.pc = programSize (sources scheme) ∧
      ticks ≤ materializeClock q R d ∧ readRect final.memory d.output d.n d.n = M ∧ Caches d final ∧
      (∀ x, (x < d.output ∨ d.output+2*d.n*d.n ≤ x) →
        (x < freshBase d ∨ workspaceEnd q R d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 2150 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,final,he,hh,hpc,ht,hValue,hCaches,hm,hi,hr⟩ :=
    materializeProgram_correct scheme hq d s hp h hSeparate hApart
  rw [quotientMatrix_eq_of_displacement d s.memory M hApart hDisp] at hValue
  exact ⟨t,final,he,hh,hpc,ht,hValue,hCaches,hm,hi,hr⟩

end NLAThinNodeMaterializeClient
