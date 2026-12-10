module

public import SpectralRegularisation.Implementation.StructuredInverseSchurUpperWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseSchurLower
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStructuredInverseSchurProgram NLAStructuredInverseSchurSetup
  NLAStructuredInverseSchurModel NLAStructuredInverseSchurRepresentation NLAStructuredInverseSchurDisjointCall
  NLAStructuredInverseSchurUpper
open NLASkinnyDenseSetup (readRect_low_frame)

theorem lower_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (original : ℕ → ℝ) (s : MachineState) (h : Caches d s)
    (hLive : LiveValues d original s) (hP : readRect s.memory (upperSolve d) d.n d.n = P d original)
    (hLayout : Layout d) (M : CMatrix d.n)
    (hKM : readRect original d.k d.n d.n*M = 1) (hMK : M*readRect original d.k d.n d.n = 1)
    (hDisp : OriginalDisplacement d original M)
    (hApart : ∀ i j : Fin d.n, leftValues d original i ≠ rightValues d original j) :
    ∃ ticks final, ChainExecution [program lowerArguments,NLAThinNodeMaterializeProgram.materializeProgram scheme] s ticks final ∧
      ticks ≤ NLAThinNodeMaterializeProgram.materializeClock q R (lowerData d)+9 ∧
      readRect final.memory (lowerSolve d) d.n d.n = Q d original ∧
      readRect final.memory (upperSolve d) d.n d.n = P d original ∧ Caches d final ∧ LiveValues d original final ∧
      (∀ x, x < lowerSolve d ∨ disjointEnd q R (lowerData d) ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 4200 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  have hArgs : NLAThinNodeMaterializeProgram.Inputs (lowerData d) (run lowerArguments {s with pc := 0}) := by
    constructor <;> simp [lowerData,lowerArguments,run,applyAssignment,value,destination,
      h.n_eq,h.w_eq,h.schurU_eq,h.rightFactor_eq,h.leftNodes_eq,h.rightNodes_eq,h.lowerSolve_eq,h.zero]
  have hArgsFrame (i : ℕ) (hi : 4200 ≤ i) : (run lowerArguments {s with pc := 0}).indices i = s.indices i := by
    apply run_index_outside
    simp [lowerArguments,destination]
    omega
  have hSep : NLAThinNodeMaterializeProgram.OutputSeparated (lowerData d) := by
    have hBounds := original_nodes_before_targets d hLayout
    exact ⟨Or.inr hBounds.2.2.2,Or.inr hBounds.2.2.1⟩
  have hNodes := LiveValues.nodes d original s hLive hLayout
  have hApartNow : NLAThinNodeMaterializeProgram.NodesApart (lowerData d) s.memory := by
    intro i hi j hj
    change rightValues d s.memory ⟨i,hi⟩ ≠ leftValues d s.memory ⟨j,hj⟩
    rw [hNodes.1,hNodes.2]
    exact Ne.symm (hApart ⟨j,hj⟩ ⟨i,hi⟩)
  have hDispNow : Matrix.diagonal (rightValues d s.memory)*Q d original-Q d original*Matrix.diagonal (leftValues d s.memory) =
      readRect s.memory (schurU d) d.n d.w*readRect s.memory (rightFactor d) d.w d.n := by
    rw [hNodes.1,hNodes.2,hLive.u_eq,hLive.right_eq]
    exact lower_displacement d original M hKM hMK hDisp
  obtain ⟨t,final,he,ht,hValue,hFinal,hm,hi,hr⟩ := disjoint_call scheme hq lowerArguments (lowerData d)
    d s h hArgs hArgsFrame hSep hApartNow (Q d original) hDispNow
  have hMemory := compact_frame q R (lowerData d) s.memory final.memory hm
  have hLow (x : ℕ) (hx : x < lowerSolve d) : final.memory x = s.memory x := hMemory x (Or.inl hx)
  have hPFinal := readRect_low_frame s.memory final.memory (upperSolve d) d.n d.n (lowerSolve d)
    (by simp [lowerSolve,squareWords]) hLow
  rw [hP] at hPFinal
  refine ⟨t,final,he,?_,hValue,hPFinal,hFinal,
    LiveValues.transfer d original s final hLive (lowerSolve d) (Nat.le_add_right _ _) hLow,hMemory,hi,hr⟩
  change t ≤ NLAThinNodeMaterializeProgram.materializeClock q R (lowerData d)+7+2 at ht
  omega

end NLAStructuredInverseSchurLower
