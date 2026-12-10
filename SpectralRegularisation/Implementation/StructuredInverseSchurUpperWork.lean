module

public import SpectralRegularisation.Implementation.StructuredInverseSchurRepresentationWork
public import SpectralRegularisation.Implementation.StructuredInverseSchurDisjointCallWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseSchurUpper
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStructuredInverseSchurProgram NLAStructuredInverseSchurSetup
  NLAStructuredInverseSchurModel NLAStructuredInverseSchurRepresentation NLAStructuredInverseSchurDisjointCall

def disjointEnd (q R : ℕ) (td : NLAThinNodeMaterializeProgram.Data) : ℕ :=
  max (td.output+2*td.n*td.n) (NLAThinNodeMaterializeThinCall.workspaceEnd q R td)

theorem compact_frame (q R : ℕ) (td : NLAThinNodeMaterializeProgram.Data)
    (original final : ℕ → ℝ)
    (hm : ∀ x, (x < td.output ∨ td.output+2*td.n*td.n ≤ x) →
      (x < NLAThinNodeMaterializeProgram.freshBase td ∨ NLAThinNodeMaterializeThinCall.workspaceEnd q R td ≤ x) →
        final x = original x) :
    ∀ x, x < td.output ∨ disjointEnd q R td ≤ x → final x = original x := by
  have hFresh : td.output ≤ NLAThinNodeMaterializeProgram.freshBase td := by
    unfold NLAThinNodeMaterializeProgram.freshBase
    omega
  intro x hx
  rcases hx with hx|hx
  · exact hm x (Or.inl hx) (Or.inl (hx.trans_le hFresh))
  · exact hm x (Or.inr ((le_max_left _ _).trans hx)) (Or.inr ((le_max_right _ _).trans hx))

theorem upper_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (d : Data) (original : ℕ → ℝ) (s : MachineState) (h : Caches d s)
    (hLive : LiveValues d original s) (hLayout : Layout d) (M : CMatrix d.n)
    (hKM : readRect original d.k d.n d.n*M = 1) (hMK : M*readRect original d.k d.n d.n = 1)
    (hDisp : OriginalDisplacement d original M)
    (hApart : ∀ i j : Fin d.n, leftValues d original i ≠ rightValues d original j) :
    ∃ ticks final, ChainExecution [program upperArguments,NLAThinNodeMaterializeProgram.materializeProgram scheme] s ticks final ∧
      ticks ≤ NLAThinNodeMaterializeProgram.materializeClock q R (upperData d)+9 ∧
      readRect final.memory (upperSolve d) d.n d.n = P d original ∧
      Caches d final ∧ LiveValues d original final ∧
      (∀ x, x < upperSolve d ∨ disjointEnd q R (upperData d) ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 4200 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  have hArgs : NLAThinNodeMaterializeProgram.Inputs (upperData d) (run upperArguments {s with pc := 0}) := by
    constructor <;> simp [upperData,upperArguments,run,applyAssignment,value,destination,
      h.n_eq,h.w_eq,h.leftFactor_eq,h.schurV_eq,h.leftNodes_eq,h.rightNodes_eq,h.upperSolve_eq,h.zero]
  have hArgsFrame (i : ℕ) (hi : 4200 ≤ i) : (run upperArguments {s with pc := 0}).indices i = s.indices i := by
    apply run_index_outside
    simp [upperArguments,destination]
    omega
  have hSep : NLAThinNodeMaterializeProgram.OutputSeparated (upperData d) := by
    have hBounds := original_nodes_before_targets d hLayout
    exact ⟨Or.inr hBounds.1,Or.inr hBounds.2.1⟩
  have hNodes := hLive.nodes d original s hLayout
  have hApartNow : NLAThinNodeMaterializeProgram.NodesApart (upperData d) s.memory := by
    intro i hi j hj
    change leftValues d s.memory ⟨i,hi⟩ ≠ rightValues d s.memory ⟨j,hj⟩
    rw [hNodes.1,hNodes.2]
    exact hApart ⟨i,hi⟩ ⟨j,hj⟩
  have hDispNow : Matrix.diagonal (leftValues d s.memory)*P d original-P d original*Matrix.diagonal (rightValues d s.memory) =
      readRect s.memory (leftFactor d) d.n d.w*readRect s.memory (schurV d) d.w d.n := by
    rw [hNodes.1,hNodes.2,hLive.left_eq,hLive.v_eq]
    exact upper_displacement d original M hKM hMK hDisp
  obtain ⟨t,final,he,ht,hValue,hFinal,hm,hi,hr⟩ := disjoint_call scheme hq upperArguments (upperData d)
    d s h hArgs hArgsFrame hSep hApartNow (P d original) hDispNow
  have hMemory := compact_frame q R (upperData d) s.memory final.memory hm
  have hLow (x : ℕ) (hx : x < upperSolve d) : final.memory x = s.memory x := hMemory x (Or.inl hx)
  refine ⟨t,final,he,?_,hValue,hFinal,hLive.transfer d original s final (upperSolve d) le_rfl hLow,hMemory,hi,hr⟩
  change t ≤ NLAThinNodeMaterializeProgram.materializeClock q R (upperData d)+7+2 at ht
  omega

end NLAStructuredInverseSchurUpper
