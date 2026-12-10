module

public import SpectralRegularisation.Implementation.RootIndividualRoundStoredWork
public import SpectralRegularisation.Implementation.RootIndividualRoundCorrectedScanWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootReferenceContinuation NLARootRecurrentSelector NLABalancedRecoveryStageSequence NLARootTerminalContinuation
  NLAExternalUniformMatrixBackend NLARootGeneralGenerator
open scoped Matrix.Norms.L2Operator BigOperators

def individualRoundProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  keepRoundControls (roundCorrected sch be)

/-- Every executed individual choice re-establishes the same stored input and
parameter conditions. The next invocation starts from the returned machine state. -/
theorem individual_round_next {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} {b : MachineState} {j : ℕ}
    (acc : accelerated p) (h : StoredRound p A base j b) (controls : RoundControls p b) :
    ∃ (v : ℕ) (r f : MachineState), execute secondSelector v {b with pc:=0}=some f ∧ Halted secondSelector f ∧
      RoundObservation p A base j b r f ∧
      (f.indices 114016=1 → ∃ (t : ℕ) (out : MachineState),
        execute (individualRoundProgram sch be) t {b with pc:=0}=some out ∧
        Halted (individualRoundProgram sch be) out ∧ StoredRound p A base (j+1) out ∧
        RoundControls p out ∧ j+1<T p) := by
  obtain ⟨v,r,f,ev,hv,_,obs⟩:=scan_stored_round h controls
  refine ⟨v,r,f,ev,hv,obs,?_⟩
  intro flag
  obtain ⟨d,k,t,w,a,c,root,ar,Ab,Ad,ready,last,ex,hx,_,live,_,_,_,_,_,_,_,_,_,ledger,limit,
    norms,mat,_⟩:=round_corrected_from_scan sch hq be adopt obs flag acc controls.level controls.radius
      controls.delta ev hv
  have next : StoredRound p A base (j+1) last := ⟨h.seed,ledger,mat,live,norms⟩
  obtain ⟨out,eo,ho,ctl,mem,ix⟩:=keep_round_controls _ b last _ controls ex hx
  exact ⟨_,out,eo,ho,stored_round_frame next mem ix,ctl,limit⟩

end NLARootIndividualReference
end
