module

public import SpectralRegularisation.Implementation.RootIndividualRoundPencilInputWork
public import SpectralRegularisation.Implementation.RootSecondIndividualExecutedPencilWork
public import SpectralRegularisation.Implementation.RootRepeatedGuardedLevelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootGeneralGenerator NLARootRecurrentSelector
  NLARootReferenceContinuation NLABalancedRecoveryStageSequence NLARootRecurrentPencil

def roundPenalty : Program := sequenceProgram (NLARootPenaltyParameters.guarded roundDirections) NLARootRecurrentPenalty.code

def roundPencilProgram : Program := sequenceProgram roundPenalty NLARootFirstIndividualPencil.program

theorem round_pencil_level {p : Parameters} {A base : CMatrix p.n} {b ready f : MachineState} {round v : ℕ}
    (h : RoundObservation p A base round b ready f)
    (level : b.indices 91010=p.L) (radius : b.registers 106180=p.radius) (delta : b.registers 90000=p.delta)
    (ef : execute secondSelector v {b with pc:=0}=some f)
    (hf : Halted secondSelector f) :
    ∃ (d j t k : ℕ) (g a raw last : MachineState),
      let duration:=5+1+(v+1+d)+1+4+1+j
      let B:=physicalB p.n b
      let F:=NLARootRecurrentPenalty.adjusted p.n g
      let Q:=B.charpoly-(B+F).charpoly
      execute roundPenalty duration {b with pc:=0}=some a ∧
      execute roundPencilProgram (duration+1+t) {b with pc:=0}=some last ∧ Halted roundPencilProgram last ∧
      execute NLARootFirstIndividualPencil.program t {a with pc:=0}=some raw ∧ Halted NLARootFirstIndividualPencil.program raw ∧ last=relocateState roundPenalty.length raw ∧
      NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k ∧
      (∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),NLAIndividualAllocatedDirectionsExecution.inputWeights
        (NLARootRecurrentDirection.input f) i=(NLAIndividualReferenceSelector.weight ready i.val:ℝ)) ∧
      a.memory=g.memory ∧ (∀ i,NLARootRecurrentPenalty.livePort i → a.indices i=g.indices i) ∧ a.indices 91010=p.L ∧ a.registers 106180=p.radius ∧
      d≤5+20000*(p.n+1)^2 ∧ j≤4+80*(p.n+1)^2 ∧ t≤NLARootFirstIndividualPencil.clock p.n ∧
      NLAExponentialWeightCoefficientProgram.coefficientInput last=coefficient p (physicalE p.n b) F ∧
      (∀ i : ℕ,i<p.n+1 →
        NLAPolynomialDegree.readComplex last.memory (last.indices 126150) i=B.charpoly.coeff i ∧
        NLAPolynomialDegree.readComplex last.memory (last.indices 126151) i=(B+F).charpoly.coeff i ∧
        NLAPolynomialDegree.readComplex last.memory (last.indices 126152) i=Q.coeff i) ∧
      ∀ y : ℂ,(B+y • F).charpoly=B.charpoly-Polynomial.C y*Q := by
  obtain ⟨d,k,g0,ed,hd,cd,result,w⟩ := observed_directions h
  let g:=relocateState secondSelector.length g0
  have eg : execute roundDirections (v+1+d) {b with pc:=0}=some g := execute_sequence _ _ _ _ _ _ _ ef hf ed
  have hg : Halted roundDirections g := halted_sequence _ _ _ hd
  have res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k := result.pc_transfer _
  have frame := h.frame
  have spans:=h.live
  have dim:=(frame.ports 0 (by decide)).trans h.dimension
  obtain ⟨nd,ps,us,vs,err⟩:=NLARootRecurrentDirection.physical_frame dim (frame_spans frame spans) res
  have pe:=err.trans (read_after_selector frame spans).2.1
  obtain ⟨j,a,ea,ha,cj,mem,ix,lev,rad,val⟩:=NLARootRecurrentPenalty.guarded_level_output _ eg hg level radius delta nd ps us vs
  have I (i : ℕ) (hi : needed i) : a.indices i=g.indices i:=by
    apply ix; simp only [needed,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨t,last,el,hl,ct,equal,words,pencil⟩:=from_round h frame res mem I
  have F : rowOuter (NLARootRecurrentPencil.col p.n a 110014) (NLARootRecurrentPencil.col p.n a 110015)=NLARootRecurrentPenalty.adjusted p.n g :=by
    simp only [NLARootRecurrentPencil.col,NLARootRecurrentPenalty.adjusted,mem,I 110014 (by decide),I 110015 (by decide)]
    rfl
  rw [F] at words pencil
  rw [pe] at val
  have joined:=execute_sequence _ _ _ _ _ _ _ ea ha el
  have endp:=halted_sequence roundPenalty NLARootFirstIndividualPencil.program last hl
  exact ⟨d,j,t,k,g,a,last,_,ea,joined,endp,el,hl,rfl,res,w,mem,ix,lev,rad,cd,cj,ct,equal.trans val,words,pencil⟩
end NLARootIndividualReference
end
