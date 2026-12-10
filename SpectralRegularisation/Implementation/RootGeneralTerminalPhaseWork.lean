module

public import SpectralRegularisation.Implementation.RootGeneralTerminalGainWork
public import SpectralRegularisation.Implementation.RootTerminalLoopPhaseWork
public import SpectralRegularisation.Implementation.RootTerminalLoopControlsWork
public import SpectralRegularisation.Implementation.RootTerminalLoopDirectionsWork
public import SpectralRegularisation.Implementation.RootTerminalLoopPencilWork
public import SpectralRegularisation.Implementation.RootWeightedNormalizationPortsWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentPhaseWork
public import SpectralRegularisation.Implementation.RootWeightedPhaseUpdateWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentPencilWork
public import SpectralRegularisation.Implementation.RootRecurrentWeightedPhaseOutputWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootTerminalExecution NLARootIndividualReference NLABalancedRecoveryStageSequence NLARootLiteralFirstSelection
  NLAExternalUniformMatrixBackend NLARootRecurrentPhase NLARootFirstIndividualPencil
open scoped Matrix.Norms.L2Operator

attribute [local irreducible] NLARootFirstIndividualPhase.program NLARootFirstIndividualPhase.size
  NLARootFirstIndividualPhase.returned NLARootFirstIndividualPencil.program
  NLARootFirstIndividualPencil.F NLARootFirstIndividualPencil.B NLARootFirstIndividualPencil.Q rescanProgram recurringPencil recurringDirections recurringPenalty

theorem loop_phase_tariff_terminal {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend)
    {p : Parameters} {E : CMatrix p.n} {b r scan next : MachineState} {i : Fin p.n} {ticks : ℕ}
    (params : LoopControls p scan) (h : LoopScan p b r scan) (g : TerminalBasis p.n scan) (err0 : physicalE p.n b=E)
    (en : execute recurringDirections ticks {scan with pc:=0}=some next) (hn : Halted recurringDirections next)
    (dir : Directions p.n scan next i) (terminal : ¬accelerated p)
    (violation : Qterm p<‖basisProjector (matrix p.n scan 120002) (matrix p.n scan 120003) i‖ /
      NLASpectralBounds.nearestGap (nodes p.n scan) i) :
    ∃ (j k t Ab budget : ℕ) (point : ℂ) (out : MachineState),
      execute (loopPhase be) ((j+1+k)+1+t) {scan with pc:=0}=some out ∧ Halted (loopPhase be) out ∧
      j≤ticks+80*(p.n+1)^2+17 ∧ k≤NLARootFirstIndividualPencil.clock p.n ∧
      (t:ℝ)≤NLARootFirstIndividualPhase.clock be p.n Ab budget ∧
      (⟨out.registers 127040,out.registers 127041⟩:ℂ)=(p.radius:ℂ)*point ∧
      let F0:=F p.n next
      let x : Point p.n:=⟨B p.n next,E⟩
      let w:=coefficient p E F0
      let y:=phasePoint p x F0 F0 point
      (1≤Ab ∧ (Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget w ∧ budget≤2*Ab) ∧
      PhaseChoice p x F0 F0 Ab w point ∧ (∀ j,¬y.B.charpoly.IsRoot (nodes p.n scan j)) ∧
      potential p x+1≤potential p y ∧
      (∀ C : CMatrix p.n,frob C≤eta p → (9/10:ℝ)*‖y.B.charpoly.discr‖≤‖(corrected y C).B.charpoly.discr‖ →
        potential p x+1≤potential p (corrected y C)) ∧ NLARootRecurrentPhase.UpdateFrame p.n next out ∧ NormalizationPorts p.n p.L next out ∧ out.indices 31=NLARootFirstIndividualPencil.liveEnd p.n (next.indices 31) := by
  obtain ⟨j,k,a,last,_,ek,hk,cj,ck,inp,pencil,actual,fr,am,ai,carry⟩:=loop_pencil_norm_ports sch be params h g err0 en hn dir
  obtain ⟨t,kt,u,Ab,budget,jx,ker,z,sub,stop,ct,kw⟩:=weighted_execution be p.order inp
  have phase:=phase_choice p (B p.n next) E (F p.n next) (F p.n next) _ kw inp.coefficient_close pencil
  rw [actual] at phase
  let y:=phasePoint p ⟨B p.n next,E⟩ (F p.n next) (F p.n next) z
  have corr : frob (0:CMatrix p.n)≤eta p:=by simpa [frob,frobeniusSquared] using (eta_positive p).le
  have keep : (9/10:ℝ)*‖y.B.charpoly.discr‖≤‖(corrected y 0).B.charpoly.discr‖:=by
    simp only [corrected,add_zero]
    linarith only [norm_nonneg y.B.charpoly.discr]
  have gain:=recurrent_avoidance_gain_terminal p g dir terminal violation E 0 Ab _ z phase corr keep
  have bud:=kw.budgets
  rw [actual] at bud
  have scalar:=weighted_returned_scalar kw
  have whole:=execute_sequence _ _ _ _ _ _ _ ek hk sub
  have af:=update_frame_penalty dir.dimension am ai
  have pf:=update_frame_pencil fr
  have wf:=update_frame_weighted inp.dimension kw
  have endFrame:=update_frame_trans (update_frame_trans af pf) wf
  have off : last.indices 31=NLARootFirstIndividualPencil.liveEnd p.n (next.indices 31):=fr.frontier.trans
    (congrArg (NLARootFirstIndividualPencil.liveEnd p.n) (ai 31 (by decide) (by decide)))
  have cash:=(weighted_returned_metadata kw 31 (by decide) (by decide)).trans off
  refine ⟨j,k,t,Ab,budget,z,_,whole,halted_sequence _ _ _ stop,cj,ck,ct,scalar,⟨bud.1,bud.2.2.1,bud.2.2.2⟩,phase,gain.1,gain.2.1,?_,{endFrame with},{weighted_normalization_ports carry kw with},cash⟩
  intro C hc retain
  exact (recurrent_avoidance_gain_terminal p g dir terminal violation E C Ab _ z phase hc retain).2.2
#print axioms loop_phase_tariff_terminal
end NLARootTerminalContinuation
end
