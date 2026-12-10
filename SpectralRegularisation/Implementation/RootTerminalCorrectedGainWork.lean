module

public import SpectralRegularisation.Implementation.RootTerminalPhysicalGainWork
public import SpectralRegularisation.Implementation.RootTerminalPencilGeometryWork
public import SpectralRegularisation.Implementation.RootTerminalPhaseKernelWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootTerminalPhase
open Matrix DeterministicSpectralRegularisation NLARootLiteralFirstSelection
  NLARootLocalStagePotential NLARootFirstIndividualPencil NLARootFirstIndividualPhase
  NLARootTerminalExecution NLARootTerminalDirection NLAExternalUniformMatrixBackend
open scoped Matrix.Norms.L2Operator

theorem corrected_terminal_gain (p : Parameters) {A : CMatrix p.n} {δ : ℝ} {seed : Program}
    {s f : MachineState} {i : Fin p.n} (h : Result p.n A δ seed p s) (flag : s.indices 120190=3)
    (d : Directions p.n s f i)
    (violation : Qterm p<‖basisProjector (matrix p.n s 120002) (matrix p.n s 120003) i‖ /
      NLASpectralBounds.nearestGap (nodes p.n s) i)
    {Ab : ℕ} {z : ℂ} (phase : PhaseChoice p ⟨B p.n f,0⟩ (F p.n f) (F p.n f) Ab 0 z) :
    let y:=phasePoint p ⟨B p.n f,0⟩ (F p.n f) (F p.n f) z
    ∀ C : CMatrix p.n,frob C≤eta p → (9/10:ℝ)*‖y.B.charpoly.discr‖≤‖(corrected y C).B.charpoly.discr‖ →
      potential p (corrected y C)≥potential p ⟨B p.n f,0⟩+1 := by
  intro y C corr keep
  let ref:=h.reference
  let D:=terminalPencil (matrix p.n s 120001) (matrix p.n s 120002) (matrix p.n s 120003)
    (nodes p.n s) ref.inverse.1 ref.inverse.2 ref.diagonalization ref.injective i
    (f.registers 129031) (f.registers 129032)
  have hb : B p.n f=matrix p.n s 120001:=old_matrix d _ d.current_B ref.b_span
  have hd : F p.n f=outerProduct D.u D.v := by
    unfold F
    rw [d.left,d.right,NLARootFirstIndividualUpdate.adjusted_outer]
    rfl
  have act : ¬accelerated p := by
    have hh:=(flag_three h flag).1
    intro contra
    have hh2:=contra.2
    norm_num at hh2
    omega
  dsimp only [y] at keep ⊢
  rw [hb,hd] at phase keep ⊢
  exact (terminal_phase_gain p act _ 0 _ _ _ ref.inverse.1 ref.inverse.2 ref.diagonalization ref.injective
    i _ _ d.row_lower d.row_upper d.col_lower d.col_upper violation Ab 0 z C phase corr keep).2
end NLARootTerminalPhase
end
