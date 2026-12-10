module

public import SpectralRegularisation.Implementation.RootTerminalLoopControlsWork
public import SpectralRegularisation.Implementation.RootTerminalLoopDirectionsWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentPenaltyWork
public import SpectralRegularisation.Implementation.RootSecondTerminalProxyWork
public import SpectralRegularisation.Implementation.RootRepeatedPenaltyPencilPortsWork
public import SpectralRegularisation.Implementation.RootTerminalRescanArraysWork
public import SpectralRegularisation.Implementation.RootGuardPenaltyParametersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootTerminalExecution NLARootIndividualReference NLABalancedRecoveryStageSequence NLARootLiteralFirstSelection
  NLAExternalUniformMatrixBackend
open scoped Matrix.Norms.L2Operator

def loopPenalty := sequenceProgram (NLARootPenaltyParameters.guarded recurringDirections) NLARootRecurrentPenalty.code

theorem loop_penalty_level {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend)
    {p : Parameters} {E : CMatrix p.n} {b r scan next : MachineState} {i : Fin p.n} {ticks : ℕ}
    (params : LoopControls p scan) (h : LoopScan p b r scan) (g : TerminalBasis p.n scan) (err0 : physicalE p.n b=E)
    (en : execute recurringDirections ticks {scan with pc:=0}=some next) (hn : Halted recurringDirections next)
    (dir : Directions p.n scan next i) :
    ∃ (j : ℕ) (ready out : MachineState),execute (loopPenalty) j {scan with pc:=0}=some out ∧
      Halted (loopPenalty) out ∧ j≤ticks+80*(p.n+1)^2+17 ∧
      physicalE p.n ready=E ∧ NLARootRecurrentPenalty.adjusted p.n ready=NLARootFirstIndividualPencil.F p.n next ∧
      out.memory=next.memory ∧ (∀ i,NLARootRecurrentPenalty.pencilPort i → i≠91010 → out.indices i=next.indices i) ∧
      out.indices 91010=p.L ∧ out.registers 106180=p.radius ∧ NLAExponentialWeightCoefficientProgram.coefficientInput out=
        coefficient p E (NLARootFirstIndividualPencil.F p.n next) := by
  obtain ⟨a,ea,ha,am,ad,ar,al,_,ia⟩:=NLARootPenaltyParameters.guarded_run recurringDirections scan next ticks en hn
  have dim : a.indices 0=p.n:=(ia _ (by decide) (by decide) (by decide)).trans dir.dimension
  have proxy0 : scan.indices 118000+2*(p.n*p.n)≤scan.indices 31:=by
    simpa only [Nat.mul_assoc] using (frame_spans h.frame h.spans).proxy
  obtain ⟨nextspan,oldE⟩:=proxy_after_directions dir proxy0 en
  have ae : a.indices 118000=next.indices 118000:=ia _ (by decide) (by decide) (by decide)
  have af : a.indices 31=next.indices 31:=ia _ (by decide) (by decide) (by decide)
  have au : a.indices 110014=next.indices 110014:=ia _ (by decide) (by decide) (by decide)
  have av : a.indices 110015=next.indices 110015:=ia _ (by decide) (by decide) (by decide)
  have mem : a.memory=next.memory:=am
  have err : physicalE p.n a=E:=by
    unfold physicalE at ⊢
    rw [mem,ae]
    exact oldE.trans ((read_after_selector h.frame h.spans).2.1.trans err0)
  have adjusted : NLARootRecurrentPenalty.adjusted p.n a=NLARootFirstIndividualPencil.F p.n next := by
    unfold NLARootRecurrentPenalty.adjusted NLARootFirstIndividualPencil.F
    rw [mem,au,av];rfl
  obtain ⟨k,out,eo,ho,ck,om,coeff⟩:=NLARootRecurrentPenalty.exact_adjusted_coefficient p a dim
    (al.trans params.level) (ad.trans params.delta)
    (ar.trans params.radius) (by rwa [ae,af])
    (by rw [au,af];exact dir.spans _ (by decide) (by decide))
    (by rw [av,af];exact dir.spans _ (by decide) (by decide))
  obtain ⟨_,ports,rad⟩:=NLARootRecurrentPenalty.pencil_ports dim (ad.trans params.delta)
    (by rwa [ae,af]) (by rw [au,af];exact dir.spans _ (by decide) (by decide))
    (by rw [av,af];exact dir.spans _ (by decide) (by decide)) eo ho
  have indices (k : ℕ) (pk : NLARootRecurrentPenalty.pencilPort k) (nk : k≠91010) : out.indices k=next.indices k:=by
    apply (ports k pk).trans
    simp only [NLARootRecurrentPenalty.pencilPort,List.mem_cons,List.not_mem_nil,or_false] at pk
    apply ia <;> omega
  rw [err,adjusted] at coeff
  exact ⟨_,a,_,execute_sequence _ _ _ _ _ _ _ ea ha eo,halted_sequence _ _ _ ho,by omega,err,adjusted,om.trans mem,indices,(ports 91010 (by decide)).trans (al.trans params.level),rad.trans (ar.trans params.radius),coeff⟩
#print axioms loop_penalty_level
end NLARootTerminalContinuation
end
