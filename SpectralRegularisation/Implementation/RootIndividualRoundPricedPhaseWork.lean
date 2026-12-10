module

public import SpectralRegularisation.Implementation.RootIndividualRoundPhaseWork
public import SpectralRegularisation.Implementation.RootIndividualRoundAmplitudeWork
public import SpectralRegularisation.Implementation.RootIndividualRoundPencilWork
public import SpectralRegularisation.Implementation.RootIndividualRoundWeightedInputsWork
public import SpectralRegularisation.Implementation.RootIndividualRoundPencilConjugateWork
public import SpectralRegularisation.Implementation.RootIndividualRoundPencilFrameWork
public import SpectralRegularisation.Implementation.RootIndividualRoundTrialInputsWork
public import SpectralRegularisation.Implementation.RootRepeatedCoordinatePhaseFrameWork
public import SpectralRegularisation.Implementation.RootRepeatedPencilLevelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootGeneralGenerator NLARootRecurrentSelector
  NLARootReferenceContinuation NLABalancedRecoveryStageSequence NLARootRecurrentPencil NLARootRecurrentPhase
open scoped Matrix.Norms.L2Operator BigOperators

attribute [local irreducible] roundPencilProgram roundPenalty NLARootFirstIndividualPhase.program
  NLARootFirstIndividualPhase.size NLARootFirstIndividualPhase.returned NLARootFirstIndividualPencil.program

/-- Execute the phase controller from an arbitrary retained reference. The memory
preservation proof follows repeated_coordinate_phase_level. -/
theorem round_coordinate_phase_with_budget (be : UniformBackend)
    {p : Parameters} {A base : CMatrix p.n} {b ready f : MachineState} {round v : ℕ}
    (h : RoundObservation p A base round b ready f)
    (level : b.indices 91010=p.L) (radius : b.registers 106180=p.radius) (delta : b.registers 90000=p.delta)
    (ef : execute secondSelector v {b with pc:=0}=some f)
    (hf : Halted secondSelector f) :
    ∃ (d j t w k Ab Ad : ℕ) (g pen last : MachineState) (y : ℂ),
      let duration:=5+1+(v+1+d)+1+4+1+j+1+t
      let F:=NLARootRecurrentPenalty.adjusted p.n g
      let B:=physicalB p.n b
      let E:=physicalE p.n b
      execute roundPencilProgram duration {b with pc:=0}=some pen ∧
      execute (roundPhase be) (duration+1+w) {b with pc:=0}=some last ∧ Halted (roundPhase be) last ∧
      NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k ∧
      (∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),NLAIndividualAllocatedDirectionsExecution.inputWeights
        (NLARootRecurrentDirection.input f) i=(NLAIndividualReferenceSelector.weight ready i.val:ℝ)) ∧
      UpdateFrame p.n g last ∧
      (⟨last.registers 127040,last.registers 127041⟩:ℂ)=(p.radius:ℂ)*y ∧
      last.indices 91010=p.L ∧ last.indices 126020+2*p.n≤last.indices 31 ∧
      NLAIndividualMatrixVector.readVector p.n last.memory (last.indices 126020)=
        (fun i=>star (NLAIndividualMatrixVector.readVector p.n g.memory (g.indices 110013) i)) ∧
      PhaseChoice p ⟨B,E⟩ F F Ab (coefficient p E F) y ∧
      d≤5+20000*(p.n+1)^2 ∧ j≤4+80*(p.n+1)^2 ∧ t≤NLARootFirstIndividualPencil.clock p.n ∧
      (w:ℝ)≤NLARootFirstIndividualPhase.clock be p.n Ab Ad ∧
      (Ab:ℝ)≤2+128*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)) ∧ Ad≤2*Ab := by
  obtain ⟨d,j,t,k,g,a,raw,pen,ea,ep,hp,er,hr,link,res,weights,mem,ix,lev,rad,cd,cj,ct,val,words,polys⟩:=
    round_pencil_level h level radius delta ef hf
  have frame:=h.frame
  let B:=physicalB p.n b
  let E:=physicalE p.n b
  let F:=NLARootRecurrentPenalty.adjusted p.n g
  let Q:=B.charpoly-(B+F).charpoly
  have cm : pen.memory=raw.memory:=by rw [link];rfl
  have ci : pen.indices=raw.indices:=by rw [link];rfl
  have ce : NLAExponentialWeightCoefficientProgram.coefficientInput pen=NLAExponentialWeightCoefficientProgram.coefficientInput raw:=by rw [link];rfl
  have init : WeightedInputs p.n B.charpoly Q p.radius (coefficient p E F) raw:=by
    apply round_weighted_inputs h frame res mem (fun i hi=>ix i (by
      simp only [needed,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) rad er hr F
    · exact ce.symm.trans val
    · intro i hi
      have uv:=words i hi
      rw [cm,ci] at uv
      exact ⟨uv.1,uv.2.2⟩
  have pub : WeightedInputs p.n B.charpoly Q p.radius (coefficient p E F) pen:=by
    rw [link];exact {init with}
  obtain ⟨w,s,ar,Ab,Ad,id,last,y,ew,hw,cw,o⟩:=weighted_execution be p.order pub
  have chosen:=phase_choice p B E F F Q o pub.coefficient_close polys
  rw [val] at chosen
  have arr:=NLARootRecurrentDirection.round_trial_inputs h frame res
  have src:UpdateFrame p.n g a:=by
    apply update_frame_penalty arr.1 mem
    intro i hi ne
    apply ix; simp only [NLARootRecurrentPenalty.pencilPort,NLARootRecurrentPenalty.livePort,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
    omega
  have ports (i : ℕ) (hi : needed i) : a.indices i=g.indices i:=by
    apply ix; simp only [needed,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have pf:=round_selected_pencil_layout h frame res mem ports er hr
  have inter:UpdateFrame p.n a pen:=by rw [link];exact {update_frame_pencil pf with}
  have combined:=update_frame_trans (update_frame_trans src inter) (update_frame_weighted pub.dimension o)
  obtain ⟨rawspan,rawvec⟩:=round_selected_pencil_conjugate h frame res mem ports er hr
  have penSpan : pen.indices 126020+2*p.n≤pen.indices 31:=by rw [ci];exact rawspan
  have penVec : NLAIndividualMatrixVector.readVector p.n pen.memory (pen.indices 126020)=
      (fun i=>star (NLAIndividualMatrixVector.readVector p.n g.memory (g.indices 110013) i)):=by rw [ci,cm];exact rawvec
  have ixC:=weighted_returned_indices o 126020 (by decide) (Or.inl (by decide))
  have hiC : (NLARootFirstIndividualPhase.returned last).indices 126020+2*p.n≤(NLARootFirstIndividualPhase.returned last).indices 31:=by
    rw [ixC];exact penSpan.trans (update_frame_weighted pub.dimension o).grows
  have valC : NLAIndividualMatrixVector.readVector p.n (NLARootFirstIndividualPhase.returned last).memory
      ((NLARootFirstIndividualPhase.returned last).indices 126020)=
      (fun i=>star (NLAIndividualMatrixVector.readVector p.n g.memory (g.indices 110013) i)):=by
    rw [ixC,NLAIndividualAllocatedDirectionsState.vector_prefix p.n _ _ _ _ penSpan (fun i hi=>weighted_returned_memory o i (Or.inl hi))]
    exact penVec
  have levelPen : pen.indices 91010=p.L:=by rw [ci,pf.kept 91010 (by decide) (Or.inl (by decide)) (Or.inl (by decide))]; exact lev
  have finalLevel:=(weighted_returned_indices o 91010 (by decide) (Or.inl (by decide))).trans levelPen
  have ab := o.budgets.2.2.1
  rw [val] at ab
  have amplitude := (individual_amplitude_bound h res weights).2 Ab ab
  exact ⟨d,j,t,w,k,Ab,Ad,g,pen,_,y,ep,execute_sequence _ _ _ _ _ _ _ ep hp ew,halted_sequence _ _ _ hw,
    res,weights,{combined with},weighted_returned_scalar o,finalLevel,hiC,valC,chosen,cd,cj,ct,cw,amplitude,o.budgets.2.2.2⟩
end NLARootIndividualReference
end
