module

public import SpectralRegularisation.Implementation.RootIndividualRoundObservationWork
public import SpectralRegularisation.Implementation.RootRepeatedTrialBootstrapWork
public import SpectralRegularisation.Implementation.RootIndividualGuardedBasisWindowWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootTerminalContinuation NLARootRecurrentSelector
open scoped Matrix.Norms.L2Operator BigOperators

theorem first_observed_round {p : Parameters} {A : CMatrix p.n} {dir sel b r f : MachineState}
    {z : ℂ} {δ : ℝ} {program : Program} {t : ℕ}
    (origin : NLARootFirstIndividualCall.Result p.n A δ program p sel dir t)
    (flag : sel.indices 120190=1) (obs : SelectedAgain p A dir z b r f)
    (bound : ‖A‖≤1) (normalized : InstalledNorms p b) (frame : Frame b f) :
    RoundObservation p A (NLARootFirstIndividualPencil.B p.n dir) 1 b r f := by
  let base := NLARootFirstIndividualPencil.B p.n dir
  obtain ⟨close,discr,proxy,_⟩ := retained_seed_budget origin obs
  obtain ⟨large,_,mass,_⟩ := NLARootFirstIndividualCall.called_certificate _ _ _ _ _ _ _ _ origin flag
  have count : p.n ≤ ∑ i : Fin p.n, NLAIndividualReferenceSelector.weight dir i :=
    mass.trans_eq (NLARootFirstIndividualGain.sum_weights dir p.n origin.reference.dimension)
  have mR : (p.n:ℝ) ≤ ∑ i : Fin p.n, (NLAIndividualReferenceSelector.weight dir i:ℝ) := by
    exact_mod_cast count
  have hn : (100:ℝ) ≤ p.n := by exact_mod_cast (show 100≤p.n by omega)
  obtain ⟨m,spans,_,cap,gain⟩ := obs.installed
  have start : potential p ⟨base,0⟩ = Real.log ‖base.charpoly.discr‖ := by
    simp [potential,frobeniusSquared]
  change potential p ⟨base,0⟩+_ ≤ potential p ⟨physicalB p.n b,physicalE p.n b⟩ at gain
  rw [start] at gain
  have seed : TerminalSeed p A base := ⟨bound,close,discr⟩
  have ledger : TerminalLedger p base 1 ⟨physicalB p.n b,physicalE p.n b⟩ :=
    ⟨by simpa using proxy,by push_cast; linarith only [gain,mR,hn],m.simple,cap.le⟩
  refine ⟨seed,ledger,m.dimension,spans,normalized,m.left_inverse,m.right_inverse,m.diagonalization,
    m.injective,obs.dimension,obs.radius,obs.threshold,?_,obs.scores,obs.output,frame⟩
  rw [origin.first_selection.parameter_depth]
  exact obs.allowed

end NLARootIndividualReference
end
