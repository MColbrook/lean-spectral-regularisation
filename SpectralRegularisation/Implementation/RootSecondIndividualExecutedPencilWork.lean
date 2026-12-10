module

public import SpectralRegularisation.Implementation.RootPencilFromRepeatedSelectionWork
public import SpectralRegularisation.Implementation.RootRepeatedPenaltyFrameWork
public import SpectralRegularisation.Implementation.RootRepeatedIndividualGainWork
public import SpectralRegularisation.Implementation.RootRepeatedIndividualPenaltyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootGeneralGenerator NLARootRecurrentSelector
  NLARootReferenceContinuation NLABalancedRecoveryStageSequence NLARootRecurrentPencil

def repeatedPencil {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  sequenceProgram (repeatedPenalty sch be) NLARootFirstIndividualPencil.program

theorem repeated_pencil {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend)
    {p : Parameters} {A : CMatrix p.n} {dir b ready f : MachineState} {z : ℂ} {u v : ℕ}
    (h : SelectedAgain p A dir z b ready f)
    (level : dir.indices 91010=p.L) (radius : dir.registers 106180=p.radius) (delta : dir.registers 90000=p.delta)
    (eb : execute (NLARootSelectorParameters.guarded (installedProgram sch be)) u {dir with pc:=0}=some b)
    (hb : Halted (NLARootSelectorParameters.guarded (installedProgram sch be)) b)
    (ef : execute (reselectProgram sch be) (u+1+v) {dir with pc:=0}=some f)
    (hf : Halted (reselectProgram sch be) f) :
    ∃ (d j t k : ℕ) (g a raw last : MachineState),
      let duration:=5+1+(u+1+v+1+d)+1+4+1+j
      let B:=physicalB p.n b
      let F:=NLARootRecurrentPenalty.adjusted p.n g
      let Q:=B.charpoly-(B+F).charpoly
      execute (repeatedPenalty sch be) duration {dir with pc:=0}=some a ∧
      execute (repeatedPencil sch be) (duration+1+t) {dir with pc:=0}=some last ∧ Halted (repeatedPencil sch be) last ∧
      execute NLARootFirstIndividualPencil.program t {a with pc:=0}=some raw ∧ Halted NLARootFirstIndividualPencil.program raw ∧ last=relocateState (repeatedPenalty sch be).length raw ∧
      NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k ∧
      (∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),NLAIndividualAllocatedDirectionsExecution.inputWeights
        (NLARootRecurrentDirection.input f) i=(NLAIndividualReferenceSelector.weight ready i.val:ℝ)) ∧
      a.memory=g.memory ∧ (∀ i,NLARootRecurrentPenalty.livePort i → a.indices i=g.indices i) ∧ a.registers 106180=p.radius ∧
      d≤5+20000*(p.n+1)^2 ∧ j≤4+80*(p.n+1)^2 ∧ t≤NLARootFirstIndividualPencil.clock p.n ∧
      NLAExponentialWeightCoefficientProgram.coefficientInput last=coefficient p (physicalE p.n b) F ∧
      (∀ i : ℕ,i<p.n+1 →
        NLAPolynomialDegree.readComplex last.memory (last.indices 126150) i=B.charpoly.coeff i ∧
        NLAPolynomialDegree.readComplex last.memory (last.indices 126151) i=(B+F).charpoly.coeff i ∧
        NLAPolynomialDegree.readComplex last.memory (last.indices 126152) i=Q.coeff i) ∧
      ∀ y : ℂ,(B+y • F).charpoly=B.charpoly-Polynomial.C y*Q := by
  obtain ⟨d,k,g,eg,hg,cd,res,w,frame⟩:=next_directions sch be h eb hb ef hf
  have spans:=h.installed.2.1
  have dim:=(frame.ports 0 (by decide)).trans h.installed.1.dimension
  obtain ⟨nd,ps,us,vs,err⟩:=NLARootRecurrentDirection.physical_frame dim (frame_spans frame spans) res
  have pe:=err.trans (read_after_selector frame spans).2.1
  obtain ⟨j,a,ea,ha,cj,mem,ix,rad,val⟩:=NLARootRecurrentPenalty.guarded_output _ eg hg level radius delta nd ps us vs
  have I (i : ℕ) (hi : needed i) : a.indices i=g.indices i:=by
    apply ix; simp only [needed,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨t,last,el,hl,ct,equal,words,pencil⟩:=from_selected h frame res mem I
  have F : rowOuter (NLARootRecurrentPencil.col p.n a 110014) (NLARootRecurrentPencil.col p.n a 110015)=NLARootRecurrentPenalty.adjusted p.n g :=by
    simp only [NLARootRecurrentPencil.col,NLARootRecurrentPenalty.adjusted,mem,I 110014 (by decide),I 110015 (by decide)]
    rfl
  rw [F] at words pencil
  rw [pe] at val
  have joined:=execute_sequence _ _ _ _ _ _ _ ea ha el
  have endp:=halted_sequence (repeatedPenalty sch be) NLARootFirstIndividualPencil.program last hl
  exact ⟨d,j,t,k,g,a,last,_,ea,joined,endp,el,hl,rfl,res,w,mem,ix,rad,cd,cj,ct,equal.trans val,words,pencil⟩
end NLARootIndividualReference
end
