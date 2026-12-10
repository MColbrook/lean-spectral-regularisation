module

public import SpectralRegularisation.Implementation.RootTerminalRescanWork
public import SpectralRegularisation.Implementation.RootTerminalTrialGeometryWork
public import SpectralRegularisation.Implementation.RootFirstIndividualInstalledWork
public import SpectralRegularisation.Implementation.RootOldPoleSeedDiscriminantWork

@[expose] public section

/-! Recover the paper's discriminant floor and perturbation budget after the
first accepted individual update, using the old selector and new physical arrays. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootLiteralFirstSelection
open scoped Matrix.Norms.L2Operator BigOperators

open NLARootIndividualReference NLARootTerminalContinuation NLARootTerminalExecution NLARootTerminalPhase
theorem installed_terminal_bootstrap {p : Parameters} {A : CMatrix p.n} {dir out s : MachineState}
    {δ : ℝ} {seed : Program} {z : ℂ} {i : Fin p.n}
    (h : Result p.n A δ seed p s) (d : Directions p.n s dir i) (normA : ‖A‖≤1)
    (done : TerminalReturn p A (NLARootFirstIndividualPencil.B p.n dir)
      (((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir) out) :
    let B:=physicalB p.n out
    let E:=physicalE p.n out
    frob E<p.delta/(2:ℝ)^10 ∧ ‖B-A‖<p.delta/3 ∧ ‖B‖<2 ∧ G0 p<‖B.charpoly.discr‖ ∧
      B.charpoly.Separable := by
  obtain ⟨m,_,_,smallNorm,gain⟩:=done
  let B0:=NLARootFirstIndividualPencil.B p.n dir
  let F:=((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir
  let x : Point p.n:=⟨physicalB p.n out,physicalE p.n out⟩
  have ref:=current_reference h.reference d
  have en:=h.parameter_delta
  have gap:=ref.node_gap
  rw [←en] at gap
  have hn : 1≤p.n:=by have:=p.order;omega
  have seed:=NLARootOldPoleSeedDiscriminant.charpoly_discr_lower hn B0 _ _ _ ref.inverse.2
    ref.diagonalization (p.delta/(8*(p.n:ℝ))) (by have:=p.delta_positive;positivity) gap
  have dist : ‖B0-A‖<p.delta/4:=en ▸ ref.error
  have nz:=NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero _ (physicalB p.n out).charpoly_monic m.simple
  have proxy : proxyError B0 x≤eta p:=by
    change frob (physicalB p.n out-B0-physicalE p.n out)≤eta p
    have same : physicalE p.n out=F:=m.error
    rw [same,show physicalB p.n out-B0-F=physicalB p.n out-(B0+F) by abel]
    exact m.small
  have tpos : 1≤(T p:ℝ):=by
    have npos : 0<p.n:=by omega
    have lpos:=p.level_positive
    have t : 0<T p:=by unfold T; positivity
    exact_mod_cast t
  have mass : eta p≤(T p:ℝ)*eta p:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right tpos (eta_positive p).le
  have start : potential p ⟨B0,0⟩=Real.log ‖B0.charpoly.discr‖:=by
    simp [potential,frobeniusSquared]
  change potential p ⟨B0,0⟩+_≤potential p x at gain
  rw [start] at gain
  have floor : Real.log ‖B0.charpoly.discr‖-2≤potential p x:=by linarith only [gain]
  exact bootstrap_from_derived_floor p A B0 x normA dist seed nz smallNorm.le (proxy.trans mass) floor

end NLARootTerminalContinuation
end
