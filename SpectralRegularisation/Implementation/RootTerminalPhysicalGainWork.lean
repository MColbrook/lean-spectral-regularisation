module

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

theorem physical_choice {backend : UniformBackend} (p : Parameters) {f initial k : MachineState}
    {ticks front Ab budget j : ℕ} {z : ℂ}
    (hp : ∀ t : ℂ,(B p.n f+t • F p.n f).charpoly=P p.n f-Polynomial.C t*Q p.n f)
    (hk : Kernel backend p.n (P p.n f) (Q p.n f) p.radius initial k ticks front Ab budget j z) :
    PhaseChoice p ⟨B p.n f,0⟩ (F p.n f) (F p.n f) Ab 0 z := by
  have hC : coefficient p 0 (F p.n f)=0 := by simp [coefficient]
  refine ⟨?_,?_,?_,?_⟩
  · change ‖0-coefficient p 0 (F p.n f)‖≤1/100
    rw [hC]
    norm_num
  · have hBudget : (1:ℝ) ≤ Ab := by exact_mod_cast hk.budgets.1
    simpa using hBudget
  · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hk.radial
  · intro w hw
    have ww:=hk.weighted w hw
    rw [hk.scalar,←hp ((p.radius:ℂ)*w),←hp ((p.radius:ℂ)*z)] at ww
    simpa only [hC,neg_zero] using ww

theorem avoidance_gain (p : Parameters) {A : CMatrix p.n} {δ : ℝ} {seed : Program}
    {s f : MachineState} {i : Fin p.n} (h : Result p.n A δ seed p s) (flag : s.indices 120190=3)
    (d : Directions p.n s f i)
    (violation : Qterm p<‖basisProjector (matrix p.n s 120002) (matrix p.n s 120003) i‖ /
      NLASpectralBounds.nearestGap (nodes p.n s) i)
    {Ab : ℕ} {z : ℂ} (phase : PhaseChoice p ⟨B p.n f,0⟩ (F p.n f) (F p.n f) Ab 0 z) :
    let y:=phasePoint p ⟨B p.n f,0⟩ (F p.n f) (F p.n f) z
    (∀ j,¬y.B.charpoly.IsRoot (nodes p.n s j)) ∧
      potential p y≥potential p ⟨B p.n f,0⟩+1 := by
  intro y
  let ref:=h.reference
  let D:=terminalPencil (matrix p.n s 120001) (matrix p.n s 120002) (matrix p.n s 120003)
    (nodes p.n s) ref.inverse.1 ref.inverse.2 ref.diagonalization ref.injective i
    (f.registers 129031) (f.registers 129032)
  have hb : B p.n f=matrix p.n s 120001:=old_matrix d _ d.current_B ref.b_span
  have hd : F p.n f=outerProduct D.u D.v := by
    unfold F
    rw [d.left,d.right,NLARootFirstIndividualUpdate.adjusted_outer]
    rfl
  have mk:=marked_and_avoids p _ _ _ _ ref.inverse.1 ref.inverse.2 ref.diagonalization ref.injective i
    _ _ d.row_lower d.row_upper d.col_lower d.col_upper violation
  have nonzero : (p.radius:ℂ)*z≠0 := by
    apply mul_ne_zero (by exact_mod_cast p.radius_positive.ne')
    intro hz
    have hz1:=phase.radius.1
    rw [hz,norm_zero] at hz1
    norm_num at hz1
  have act : ¬accelerated p := by
    have hh:=(flag_three h flag).1
    intro contra
    have hh2:=contra.2
    norm_num at hh2
    omega
  have keep : (9/10:ℝ)*‖y.B.charpoly.discr‖≤‖(corrected y 0).B.charpoly.discr‖ := by
    simp only [corrected,add_zero]
    linarith only [norm_nonneg y.B.charpoly.discr]
  have corr : frob (0:CMatrix p.n)≤eta p := by
    simpa [frob,frobeniusSquared] using (eta_positive p).le
  constructor
  · change ∀ j,¬(B p.n f+((p.radius:ℂ)*z) • F p.n f).charpoly.IsRoot (nodes p.n s j)
    rw [hb,hd]
    exact mk.2.2.2 _ nonzero
  · dsimp only [y] at keep ⊢
    rw [hb,hd] at phase keep ⊢
    exact (terminal_phase_gain p act _ 0 _ _ _ ref.inverse.1 ref.inverse.2 ref.diagonalization ref.injective
      i _ _ d.row_lower d.row_upper d.col_lower d.col_upper violation Ab 0 z 0 phase corr keep).1

end NLARootTerminalPhase
end
