module

public import SpectralRegularisation.Implementation.StructuredInverseSchurRootWork
public import SpectralRegularisation.Implementation.FastGramInverseAlgebraWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseSchurClient
open scoped ComplexOrder
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot
  NLAStructuredInverseSchurProgram NLAStructuredInverseSchurSetup NLAStructuredInverseSchurModel
  NLAStructuredInverseSchurRepresentation NLAStructuredInverseSchurTrace NLAStructuredInverseSchurRoot

/-- Positive definiteness and the actual first-child inverse prove the next
stored Schur block positive. Its stored generators have unchanged width w.
No Schur matrix, desired diagonal or successful second-child witness is input. -/
theorem schurProgram_positive_next {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (s : MachineState) (hp : s.pc = 0) (h : Inputs d s) (hLayout : Layout d) (M : CMatrix d.n)
    (hKM : readRect s.memory d.k d.n d.n*M = 1) (hMK : M*readRect s.memory d.k d.n d.n = 1)
    (hDisp : OriginalDisplacement d s.memory M)
    (hPositive : (Matrix.fromBlocks M (readRect s.memory d.b d.n d.n)
      (readRect s.memory d.c d.n d.n) (readRect s.memory d.lowerRight d.n d.n)).PosDef)
    (hApart : ∀ i j : Fin d.n, leftValues d s.memory i ≠ rightValues d s.memory j)
    (hInjective : Function.Injective (rightValues d s.memory)) :
    ∃ ticks final, execute (schurProgram scheme) ticks s = some final ∧ Halted (schurProgram scheme) final ∧
      ticks ≤ schurClock q R d ∧ (readRect final.memory (schurBase d) d.n d.n).PosDef ∧
      Matrix.diagonal (rightValues d final.memory)*readRect final.memory (schurBase d) d.n d.n-
        readRect final.memory (schurBase d) d.n d.n*Matrix.diagonal (rightValues d final.memory) =
          readRect final.memory (schurU d) d.n d.w*readRect final.memory (schurV d) d.w d.n ∧
      readRect final.memory (schurBase d) d.n d.n = S d s.memory ∧
      readRect final.memory (upperSolve d) d.n d.n = P d s.memory ∧
      readRect final.memory (lowerSolve d) d.n d.n = Q d s.memory ∧ Caches d final ∧ LiveValues d s.memory final ∧
      (∀ x, x < d.base ∨ workspaceEnd q R d ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 4300 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,final,he,hh,hpc,ht,hS,hP,hQ,hC,hCache,hLive,hm,hi,hr⟩ :=
    schurProgram_correct scheme hq d s hp h hLayout M hKM hMK hDisp hApart hInjective
  have hPositiveS : (S d s.memory).PosDef :=
    (NLAFastGramInverseAlgebra.next_pivot_positive M (readRect s.memory d.k d.n d.n)
      (readRect s.memory d.b d.n d.n) (readRect s.memory d.c d.n d.n)
      (readRect s.memory d.lowerRight d.n d.n) hPositive hKM).2
  refine ⟨t,final,he,hh,ht,by rw [hS];exact hPositiveS,?_,hS,hP,hQ,hCache,hLive,hm,hi,hr⟩
  have hNodes := LiveValues.nodes d s.memory final hLive hLayout
  rw [hNodes.2,hS,hLive.u_eq,hLive.v_eq]
  exact schur_displacement d s.memory M hKM hMK hDisp

end NLAStructuredInverseSchurClient
