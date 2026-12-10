module

public import SpectralRegularisation.Implementation.RootTerminalFastPhasePortsWork
public import SpectralRegularisation.Implementation.RootTerminalLoopUpdateWork
public import SpectralRegularisation.Implementation.RootTerminalLoopPhaseTariffWork
public import SpectralRegularisation.Implementation.RootIndividualExactFrontierWork
public import SpectralRegularisation.Implementation.RootTerminalLoopControlsWork
public import SpectralRegularisation.Implementation.RootTerminalLoopDirectionsWork
public import SpectralRegularisation.Implementation.RootTerminalLoopPhaseWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentTrialWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentPhaseNormPortsWork
public import SpectralRegularisation.Implementation.RootWeightedPhaseUpdatePortsWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentPhaseWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootTerminalExecution NLARootIndividualReference NLABalancedRecoveryStageSequence NLARootLiteralFirstSelection
  NLAExternalUniformMatrixBackend NLARootRecurrentPhase NLARootFirstIndividualPencil NLAMatrixMemoryRefinement
open scoped Matrix.Norms.L2Operator

attribute [local irreducible] NLARootFirstIndividualPhase.program NLARootFirstIndividualPhase.size
  NLARootFirstIndividualPhase.returned NLARootFirstIndividualPencil.program NLARootFirstIndividualUpdate.pairProgram
  NLARootFirstIndividualPencil.F NLARootFirstIndividualPencil.B rescanProgram recurringPencil fastDirections recurringPenalty recurringPhase

def fastLoopUpdate {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) := sequenceProgram (fastLoopPhase be) (NLARootFirstIndividualUpdate.pairProgram sch)

theorem fast_trial_tariff {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) (be : UniformBackend)
    {p : Parameters} {E : CMatrix p.n} {b r scan next : MachineState} {i : Fin p.n} {ticks : ℕ}
    (params : LoopControls p scan) (h : LoopScan p b r scan) (g : TerminalBasis p.n scan) (err0 : physicalE p.n b=E)
    (en : execute fastDirections ticks {scan with pc:=0}=some next) (hn : Halted fastDirections next)
    (dir : Directions p.n scan next i) (terminal : ¬accelerated p)
    (violation : Qterm p<‖basisProjector (matrix p.n scan 120002) (matrix p.n scan 120003) i‖ /
      NLASpectralBounds.nearestGap (nodes p.n scan) i) :
    ∃ (j k t m Ab budget : ℕ) (point : ℂ) (phased out : MachineState),
      execute (fastLoopPhase be) ((j+1+k)+1+t) {scan with pc:=0}=some phased ∧ Halted (fastLoopPhase be) phased ∧
      execute (fastLoopUpdate sch be) (((j+1+k)+1+t)+1+m) {scan with pc:=0}=some out ∧ Halted (fastLoopUpdate sch be) out ∧
      j≤ticks+80*(p.n+1)^2+17 ∧ k≤NLARootFirstIndividualPencil.clock p.n ∧
      (t:ℝ)≤NLARootFirstIndividualPhase.clock be p.n Ab budget ∧
      m≤29+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(p.n+1)^2 ∧
      (⟨phased.registers 127040,phased.registers 127041⟩:ℂ)=(p.radius:ℂ)*point ∧
      let F0:=F p.n next
      let x : Point p.n:=⟨B p.n next,E⟩
      let w:=coefficient p E F0
      let y:=phasePoint p x F0 F0 point
      (1≤Ab ∧ (Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget w ∧ budget≤2*Ab) ∧
      PhaseChoice p x F0 F0 Ab w point ∧ (∀ j,¬y.B.charpoly.IsRoot (nodes p.n scan j)) ∧ potential p x+1≤potential p y ∧
      (∀ C : CMatrix p.n,frob C≤eta p → (9/10:ℝ)*‖y.B.charpoly.discr‖≤‖(corrected y C).B.charpoly.discr‖ →
        potential p x+1≤potential p (corrected y C)) ∧ out.indices 0=p.n ∧ phased.indices 31≤out.indices 127205 ∧
      out.indices 127205+2*(p.n*p.n)≤out.indices 111013 ∧ out.indices 111013+2*(p.n*p.n)≤out.indices 31 ∧
      (∀ u, u<phased.indices 31 → out.memory u=phased.memory u) ∧
      readMatrix out.memory (out.indices 127205) p.n=y.B ∧ readMatrix out.memory (out.indices 111013) p.n=y.E ∧
      NormalizationPorts p.n p.L next out ∧ NLARootIndividualCoordinateCall.rawScalar out=(p.radius:ℂ)*point ∧
      out.indices 31=NLARootFirstIndividualUpdate.singleEnd q R p.n (NLARootFirstIndividualUpdate.singleEnd q R p.n (NLARootFirstIndividualPencil.liveEnd p.n (next.indices 31))) := by
  obtain ⟨j,k,t,Ab,budget,z,phased,ep,hp,cj,ck,ct,scalar,limits,phase,avoid,gain,keep,fr,carry,front⟩:=
    fast_phase_tariff sch be params h g err0 en hn dir terminal violation
  have source:=frame_spans h.frame h.spans
  have bspan : next.indices 120001+2*(p.n*p.n)≤next.indices 31:=by
    rw [dir.current_B];simpa only [Nat.mul_assoc] using source.current.trans dir.grows
  obtain ⟨espan,err⟩:=fast_proxy_after_directions dir (by simpa only [Nat.mul_assoc] using source.proxy) en
  have oldE:=err.trans ((read_after_selector h.frame h.spans).2.1.trans err0)
  obtain ⟨m,out,em,hm,cm,nd,lo,l1,l2,mem,idx,regs,mb,me⟩:=update_pair_ports sch hq fr bspan espan
    (dir.spans _ (by decide) (by decide)) (dir.spans _ (by decide) (by decide)) _ scalar
  have bend:=NLARootFirstIndividualUpdate.pair_end sch hq {phased with pc:=0} rfl fr.dimension
    (by change phased.indices 120001+_≤_;rw [fr.ports 120001 (by decide)];exact bspan.trans fr.grows)
    (by change phased.indices 118000+_≤_;rw [fr.ports 118000 (by decide)];exact espan.trans fr.grows)
    (by change phased.indices 110014+_≤_;rw [fr.ports 110014 (by decide)];exact (dir.spans _ (by decide) (by decide)).trans fr.grows)
    (by change phased.indices 110015+_≤_;rw [fr.ports 110015 (by decide)];exact (dir.spans _ (by decide) (by decide)).trans fr.grows) em hm
  change out.indices 31=NLARootFirstIndividualUpdate.singleEnd q R p.n (NLARootFirstIndividualUpdate.singleEnd q R p.n (phased.indices 31)) at bend
  rw [front] at bend
  rw [oldE] at me
  have whole:=execute_sequence _ _ _ _ _ _ _ ep hp em
  have nextCarry : NormalizationPorts p.n p.L next out:=by
    apply carry.extend nd (by omega) _ mem
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    apply idx <;> omega
  have raw : NLARootIndividualCoordinateCall.rawScalar out=(p.radius:ℂ)*z:=by
    unfold NLARootIndividualCoordinateCall.rawScalar
    rw [regs 127040 (by decide),regs 127041 (by decide)];exact scalar
  exact ⟨j,k,t,m,Ab,budget,z,phased,_,ep,hp,whole,halted_sequence _ _ _ hm,cj,ck,ct,cm,scalar,
    limits,phase,avoid,gain,keep,nd,lo,l1,l2,mem,mb,me,{nextCarry with},raw,bend⟩
#print axioms fast_trial_tariff
end NLARootTerminalContinuation
end
