module

public import SpectralRegularisation.Implementation.RootTerminalInductiveLedgerWork
public import SpectralRegularisation.Implementation.RootTerminalFirstReferenceBootstrapWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootLiteralFirstSelection NLARootIndividualReference NLARootTerminalExecution NLARootTerminalPhase
open scoped Matrix.Norms.L2Operator BigOperators

theorem initial_terminal_ledger {p : Parameters} {A : CMatrix p.n} {dir out s : MachineState}
    {δ : ℝ} {programSeed : Program} {z : ℂ} {i : Fin p.n}
    (h : Result p.n A δ programSeed p s) (d : Directions p.n s dir i) (normA : ‖A‖≤1)
    (done : TerminalReturn p A (NLARootFirstIndividualPencil.B p.n dir)
      (((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir) out) :
    let B0:=NLARootFirstIndividualPencil.B p.n dir
    TerminalSeed p A B0 ∧ TerminalLedger p B0 1 ⟨physicalB p.n out,physicalE p.n out⟩ := by
  intro B0
  let F:=((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir
  let m:=done.materialized
  let x : Point p.n:=⟨physicalB p.n out,physicalE p.n out⟩
  have ref:=current_reference h.reference d
  have gap:=ref.node_gap
  rw [←h.parameter_delta] at gap
  have hn : 1≤p.n:=by have:=p.order;omega
  have low:=NLARootOldPoleSeedDiscriminant.charpoly_discr_lower hn B0 _ _ _ ref.inverse.2
    ref.diagonalization (p.delta/(8*(p.n:ℝ))) (by have:=p.delta_positive;positivity) gap
  have dist : ‖B0-A‖<p.delta/4:=h.parameter_delta ▸ ref.error
  have tiny : proxyError B0 x≤eta p:=by
    change frob (physicalB p.n out-B0-physicalE p.n out)≤eta p
    have same : physicalE p.n out=F:=m.error
    rw [same,show physicalB p.n out-B0-F=physicalB p.n out-(B0+F) by abel]
    exact m.small
  have start : potential p ⟨B0,0⟩=Real.log ‖B0.charpoly.discr‖:=by simp [potential,frobeniusSquared]
  have progress:=done.gain
  change potential p ⟨B0,0⟩+1≤potential p x at progress
  rw [start] at progress
  exact ⟨⟨normA,dist,low⟩,by simpa using tiny,by simpa using progress,m.simple,done.norm.le⟩
#print axioms initial_terminal_ledger
end NLARootTerminalContinuation
end
