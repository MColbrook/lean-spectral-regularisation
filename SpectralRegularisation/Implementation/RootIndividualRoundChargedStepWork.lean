module

public import SpectralRegularisation.Implementation.RootIndividualRoundNextWork
public import SpectralRegularisation.Implementation.RootIndividualRoundWorkBudgetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootTerminalContinuation NLARootGeneralGenerator NLAExternalUniformMatrixBackend
open scoped Matrix.Norms.L2Operator BigOperators

def stateEnergy (p : Parameters) (s : MachineState) : ℝ :=
  potential p ⟨physicalB p.n s,physicalE p.n s⟩

attribute [local irreducible] potential T roundCorrected NLARootFirstIndividualPhase.clock

theorem individual_step_energy {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} {j v : ℕ} {b r f : MachineState}
    (acc : accelerated p) (obs : RoundObservation p A base j b r f) (one : f.indices 114016=1)
    (controls : RoundControls p b) (ev : execute secondSelector v {b with pc:=0}=some f)
    (hv : Halted secondSelector f) :
    ∃ (t : ℕ) (out : MachineState),execute (individualRoundProgram sch be) t {b with pc:=0}=some out ∧
      Halted (individualRoundProgram sch be) out ∧ StoredRound p A base (j+1) out ∧
      RoundControls p out ∧ j+1<T p ∧ stateEnergy p b+(p.n:ℝ)/100≤stateEnergy p out := by
  obtain ⟨d,k,t,w,a,c,root,ar,Ab,Ad,ready,last,ex,hx,_,live,_,_,_,_,_,_,_,_,_,ledger,limit,
    norms,mat,gain,_⟩:=round_corrected_from_scan sch hq be adopt obs one acc controls.level controls.radius
      controls.delta ev hv
  have next : StoredRound p A base (j+1) last := ⟨obs.seed,ledger,mat,live,norms⟩
  obtain ⟨out,eo,ho,ctl,mem,ix⟩:=keep_round_controls _ b last _ controls ex hx
  have B : physicalB p.n out=physicalB p.n last:=by unfold physicalB;rw [mem,ix _ (by decide)]
  have E : physicalE p.n out=physicalE p.n last:=by unfold physicalE;rw [mem,ix _ (by decide)]
  have mass : (p.n:ℝ)≤∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight r i.val:ℝ) := by
    exact_mod_cast (observed_individual_mass obs one).2
  have words : (∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight r i.val:ℝ))=
      ∑ i : Fin p.n, f.memory (f.indices 114012+i.val) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [obs.result.cache.stable.weight_pointer]
    exact (obs.result.cache.words i.val (by rw [obs.scan_dimension]; exact i.isLt)).symm
  rw [words] at mass
  refine ⟨_,out,eo,ho,stored_round_frame next mem ix,ctl,limit,?_⟩
  unfold stateEnergy
  rw [B,E]
  linarith only [gain,mass]

end NLARootIndividualReference
end
