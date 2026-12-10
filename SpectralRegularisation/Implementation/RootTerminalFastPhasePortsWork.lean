module

public import SpectralRegularisation.Implementation.RootTerminalFastProxyWork
public import SpectralRegularisation.Implementation.RootGeneralTerminalPhaseWork

@[expose] public section

/-! Reuse the physical penalty, pencil and weighted-phase executions after the fast, fully measured terminal direction selection. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootTerminalExecution NLARootIndividualReference NLABalancedRecoveryStageSequence NLARootLiteralFirstSelection
  NLAExternalUniformMatrixBackend
open scoped Matrix.Norms.L2Operator

def fastLoopPenalty := sequenceProgram (NLARootPenaltyParameters.guarded fastDirections) NLARootRecurrentPenalty.code

theorem fast_penalty_level {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend)
    {p : Parameters} {E : CMatrix p.n} {b r scan next : MachineState} {i : Fin p.n} {ticks : ℕ}
    (params : LoopControls p scan) (h : LoopScan p b r scan) (g : TerminalBasis p.n scan) (err0 : physicalE p.n b=E)
    (en : execute fastDirections ticks {scan with pc:=0}=some next) (hn : Halted fastDirections next)
    (dir : Directions p.n scan next i) :
    ∃ (j : ℕ) (ready out : MachineState),execute (fastLoopPenalty) j {scan with pc:=0}=some out ∧
      Halted (fastLoopPenalty) out ∧ j≤ticks+80*(p.n+1)^2+17 ∧
      physicalE p.n ready=E ∧ NLARootRecurrentPenalty.adjusted p.n ready=NLARootFirstIndividualPencil.F p.n next ∧
      out.memory=next.memory ∧ (∀ i,NLARootRecurrentPenalty.pencilPort i → i≠91010 → out.indices i=next.indices i) ∧
      out.indices 91010=p.L ∧ out.registers 106180=p.radius ∧ NLAExponentialWeightCoefficientProgram.coefficientInput out=
        coefficient p E (NLARootFirstIndividualPencil.F p.n next) := by
  obtain ⟨a,ea,ha,am,ad,ar,al,_,ia⟩:=NLARootPenaltyParameters.guarded_run fastDirections scan next ticks en hn
  have dim : a.indices 0=p.n:=(ia _ (by decide) (by decide) (by decide)).trans dir.dimension
  have proxy0 : scan.indices 118000+2*(p.n*p.n)≤scan.indices 31:=by
    simpa only [Nat.mul_assoc] using (frame_spans h.frame h.spans).proxy
  obtain ⟨nextspan,oldE⟩:=fast_proxy_after_directions dir proxy0 en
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
#print axioms fast_penalty_level
end NLARootTerminalContinuation
end


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootTerminalExecution NLARootIndividualReference NLABalancedRecoveryStageSequence NLARootLiteralFirstSelection
  NLAExternalUniformMatrixBackend NLARootRecurrentPencil NLARootRecurrentPhase NLARootFirstIndividualPencil
open scoped Matrix.Norms.L2Operator

def fastLoopPencil := sequenceProgram fastLoopPenalty NLARootFirstIndividualPencil.program

theorem fast_pencil_norm_ports {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend)
    {p : Parameters} {E : CMatrix p.n} {b r scan next : MachineState} {i : Fin p.n} {ticks : ℕ}
    (params : LoopControls p scan) (h : LoopScan p b r scan) (g : TerminalBasis p.n scan) (err0 : physicalE p.n b=E)
    (en : execute fastDirections ticks {scan with pc:=0}=some next) (hn : Halted fastDirections next)
    (dir : Directions p.n scan next i) :
    ∃ (j k : ℕ) (a last : MachineState),execute (fastLoopPenalty) j {scan with pc:=0}=some a ∧
      execute (fastLoopPencil) (j+1+k) {scan with pc:=0}=some last ∧ Halted (fastLoopPencil) last ∧
      j≤ticks+80*(p.n+1)^2+17 ∧ k≤NLARootFirstIndividualPencil.clock p.n ∧
      let F0:=F p.n next
      let B1:=B p.n next
      let Q1:=B1.charpoly-(B1+F0).charpoly
      WeightedInputs p.n B1.charpoly Q1 p.radius (coefficient p E F0) last ∧
      (∀ z : ℂ,(B1+z • F0).charpoly=B1.charpoly-Polynomial.C z*Q1) ∧
      NLAExponentialWeightCoefficientProgram.coefficientInput last=coefficient p E F0 ∧ PencilFrame p.n a last ∧
      a.memory=next.memory ∧ (∀ i,NLARootRecurrentPenalty.pencilPort i → i≠91010 → a.indices i=next.indices i) ∧ NormalizationPorts p.n p.L next last := by
  obtain ⟨j,_,a,ep,hp,ct,_,_,mem,ix,level,rad,coeff⟩:=fast_penalty_level sch be params h g err0 en hn dir
  have I (l : ℕ) (hl : NLARootRecurrentPenalty.pencilPort l) (nl : l≠91010) := ix l hl nl
  have ce (l : ℕ) (hl : NLARootRecurrentPenalty.pencilPort l) (nl : l≠91010) : NLARootRecurrentPencil.col p.n a l=NLARootRecurrentPencil.col p.n next l:=by
    unfold NLARootRecurrentPencil.col
    rw [mem,I l hl nl]
  have nd: a.indices 0=p.n:=(I _ (by decide) (by decide)).trans dir.dimension
  have nl : nodes p.n a=nodes p.n scan:=by
    have e : nodes p.n a=nodes p.n next:=by
      funext j
      change NLAPolynomialDegree.readComplex a.memory (a.indices 120004) j.val=NLAPolynomialDegree.readComplex next.memory (next.indices 120004) j.val
      rw [mem,I 120004 (by decide) (by decide)]
    exact e.trans (old_nodes dir g.live.nodes)
  have live : a.indices 120004+2*p.n≤a.indices 31:=by
    rw [I _ (by decide) (by decide),I 31 (by decide) (by decide),dir.current_nodes];exact g.live.nodes.trans dir.grows
  have sp (l : ℕ) (lo : 110012≤l) (hi:l≤110015) (pk:NLARootRecurrentPenalty.pencilPort l) :
      a.indices l+2*p.n≤a.indices 31:=by
    rw [I l pk (by omega),I 31 (by decide) (by decide)];exact dir.spans _ lo hi
  have xs:=sp 110012 (by decide) (by decide) (by decide)
  have ys:=sp 110013 (by decide) (by decide) (by decide)
  have bound (j : Fin p.n) : ‖nodes p.n a j‖≤2:=by rw [nl];exact g.node_norm j
  have bn : B p.n next=matrix p.n scan 120001:=old_matrix dir _ dir.current_B (by simpa only [Nat.mul_assoc] using g.live.current)
  have left : NLARootRecurrentPencil.col p.n a 110012=(matrix p.n scan 120003).mulVec (NLARootRecurrentPencil.col p.n a 110014):=by
    rw [ce 110012 (by decide) (by decide),ce 110014 (by decide) (by decide)]
    exact dir.coordinates_left
  have right : NLARootRecurrentPencil.col p.n a 110013=vecMul (NLARootRecurrentPencil.col p.n a 110015) (matrix p.n scan 120002):=by
    rw [ce 110013 (by decide) (by decide),ce 110015 (by decide) (by decide)]
    exact dir.coordinates_right
  obtain ⟨k,last,ek,hk,ck,val,words,linear⟩:=physical_pencil a nd live xs ys bound
    (B p.n next) (matrix p.n scan 120002) (matrix p.n scan 120003) g.xw g.wx
    (by rw [bn,nl];exact g.diag) left right
  have Fw : rowOuter (NLARootRecurrentPencil.col p.n a 110014) (NLARootRecurrentPencil.col p.n a 110015)=F p.n next:=by
    rw [ce 110014 (by decide) (by decide),ce 110015 (by decide) (by decide)];rfl
  rw [Fw] at words linear
  have fr:=pencil_frame a last nd live xs ys bound ek hk
  have actual:=val.trans coeff
  have inp : WeightedInputs p.n (B p.n next).charpoly (Q p.n next) p.radius (coefficient p E (F p.n next)) last:=
    ⟨fr.dimension,fr.radius.trans rad,by rw [actual,sub_self,norm_zero];norm_num,
      (B p.n next).charpoly_monic,by rw [bn];exact g.simple,(p_properties _ _).2,q_degree _ _ (by have:=p.order;omega),
      fr.p_live,fr.q_live,fr.node_live,fun j hj=>(words j hj).1,fun j hj=>(words j hj).2.2⟩
  have whole:=execute_sequence _ _ _ _ _ _ _ ep hp ek
  obtain ⟨span,wordsY⟩:=pencil_conjugate a last nd live xs ys bound ek hk
  have kept (i : ℕ) (hi : i∈[110012,110013,110014,110015,118000,120001,120002,120003,120004]) : last.indices i=next.indices i:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    apply (fr.kept i (by omega) (by omega) (by omega)).trans
    apply ix
    · simp only [NLARootRecurrentPenalty.pencilPort,List.mem_cons,List.not_mem_nil,or_false];omega
    · omega
  have a31:=ix 31 (by decide) (by decide)
  have carry : NormalizationPorts p.n p.L next last:=by
    refine ⟨fr.dimension,(fr.kept 91010 (by decide) (by decide) (by decide)).trans level,a31 ▸ fr.grows,kept,?_,span,?_⟩
    · intro j hj
      exact (fr.memory j (a31 ▸ hj)).trans (congrFun mem j)
    · intro j
      rw [wordsY j,mem,ix 110013 (by decide) (by decide)]
  exact ⟨j,k,a,_,ep,whole,halted_sequence _ _ _ hk,ct,ck,{inp with},linear,actual,{fr with},mem,ix,{carry with}⟩
#print axioms fast_pencil_norm_ports
end NLARootTerminalContinuation
end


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
  NLARootFirstIndividualPencil.F NLARootFirstIndividualPencil.B NLARootFirstIndividualPencil.Q rescanProgram recurringPencil fastDirections recurringPenalty

def fastLoopPhase (be : UniformBackend) := sequenceProgram fastLoopPencil (NLARootFirstIndividualPhase.program be)

theorem fast_phase_tariff {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend)
    {p : Parameters} {E : CMatrix p.n} {b r scan next : MachineState} {i : Fin p.n} {ticks : ℕ}
    (params : LoopControls p scan) (h : LoopScan p b r scan) (g : TerminalBasis p.n scan) (err0 : physicalE p.n b=E)
    (en : execute fastDirections ticks {scan with pc:=0}=some next) (hn : Halted fastDirections next)
    (dir : Directions p.n scan next i) (terminal : ¬accelerated p)
    (violation : Qterm p<‖basisProjector (matrix p.n scan 120002) (matrix p.n scan 120003) i‖ /
      NLASpectralBounds.nearestGap (nodes p.n scan) i) :
    ∃ (j k t Ab budget : ℕ) (point : ℂ) (out : MachineState),
      execute (fastLoopPhase be) ((j+1+k)+1+t) {scan with pc:=0}=some out ∧ Halted (fastLoopPhase be) out ∧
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
  obtain ⟨j,k,a,last,_,ek,hk,cj,ck,inp,pencil,actual,fr,am,ai,carry⟩:=fast_pencil_norm_ports sch be params h g err0 en hn dir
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
#print axioms fast_phase_tariff
end NLARootTerminalContinuation
end
