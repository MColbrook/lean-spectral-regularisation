module

public import SpectralRegularisation.Implementation.RootRepeatedPairAndNormalizeWork
public import SpectralRegularisation.Implementation.RootIndividualRoundTrialInputsWork
public import SpectralRegularisation.Implementation.RootIndividualRoundCoordinateInputsWork
public import SpectralRegularisation.Implementation.RootRepeatedDirectionTrialInputsWork
public import SpectralRegularisation.Implementation.RootRepeatedPhysicalCoordinateInputsWork
public import SpectralRegularisation.Implementation.RootWeightedPhaseUpdatePortsWork
public import SpectralRegularisation.Implementation.RootIndividualAllocatedCoordinatesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLARootRecurrentPhase NLAMatrixMemoryRefinement
  NLARootIndividualCoordinateCall
open scoped Matrix.Norms.L2Operator BigOperators

/-- pair_and_normalize for the reference retained at an arbitrary iteration. -/
theorem round_pair_and_normalize {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {p : Parameters} {A base : CMatrix p.n} {b r f g phase : MachineState} {round : ℕ} {k : ℕ}
    (h : RoundObservation p A base round b r f) (frame : Frame b f)
    (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (wt : ∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
      (NLAIndividualReferenceSelector.weight r i.val:ℝ)) (fr : UpdateFrame p.n g phase)
    (cs : phase.indices 126020+2*p.n≤phase.indices 31)
    (cy : readVector p.n phase.memory (phase.indices 126020)=(fun i=>star (readVector p.n g.memory (g.indices 110013) i)))
    (y : ℂ) (scalar : (⟨phase.registers 127040,phase.registers 127041⟩:ℂ)=(p.radius:ℂ)*y) :
    let ref:=roundPencil h g
    let row:=readVector p.n g.memory (g.indices 110015)
    let Z:=(p.radius:ℂ)*y
    ∃ (a c : ℕ) (tr final : MachineState),
      execute (NLARootFirstIndividualUpdate.pairProgram sch) a {phase with pc:=0}=some tr ∧
      Halted (NLARootFirstIndividualUpdate.pairProgram sch) tr ∧
      execute allocated c {tr with pc:=0}=some final ∧ Halted allocated final ∧
      a≤29+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(p.n+1)^2 ∧
      c≤27+2*NLAVectorNormalizationProgram.clock p.n ∧ Columns p.n {tr with pc:=0} final ∧
      readVector p.n tr.memory (tr.indices 110012)=ref.W.mulVec ref.u ∧
      readVector p.n tr.memory (tr.indices 126020)=(fun i=>star (vecMul row ref.X i)) ∧
      (∀ (j : ℕ), 10 ≤ j → tr.registers j=phase.registers j) ∧
      phase.indices 31≤tr.indices 127205 ∧ tr.indices 127205+2*(p.n*p.n)≤tr.indices 111013 ∧ tr.indices 111013+2*(p.n*p.n)≤tr.indices 31 ∧
      (∀ (j : ℕ), j < phase.indices 31 → tr.memory j=phase.memory j) ∧
      (∀ (i : ℕ), 90000 ≤ i → (i < 111000 ∨ 112000 ≤ i) → (i < 127201 ∨ 127205 < i) → tr.indices i=phase.indices i) ∧
      readMatrix tr.memory (tr.indices 127205) p.n=physicalB p.n b+Z • NLARootRecurrentPenalty.adjusted p.n g ∧
      readMatrix tr.memory (tr.indices 111013) p.n=physicalE p.n b+Z • NLARootRecurrentPenalty.adjusted p.n g :=by
  intro ref row Z
  obtain ⟨_,bs,es,us,vs,bEq,eEq,fEq⟩:=NLARootRecurrentDirection.round_trial_inputs h frame res
  obtain ⟨ls,_,left,right,nonzero⟩:=round_direction_coordinates h frame res wt
  obtain ⟨a,tr,ex,hx,ca,nd,back,s1,s2,mem,ix,reg,mb,me⟩:=update_pair_ports sch hq fr bs es us vs _ scalar
  have grow : phase.indices 31≤tr.indices 31:=by omega
  have pL:=fr.ports 110012 (by decide)
  have stL : phase.indices 110012+2*p.n≤phase.indices 31:=pL ▸ ls.trans fr.grows
  have iL:=ix 110012 (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  have iR:=ix 126020 (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  have eqL : readVector p.n tr.memory (tr.indices 110012)=readVector p.n g.memory (g.indices 110012):=by
    rw [iL,NLAIndividualAllocatedDirectionsState.vector_prefix p.n _ _ _ _ stL mem,pL,
      NLAIndividualAllocatedDirectionsState.vector_prefix p.n _ _ _ _ ls fr.memory]
  have eqR : readVector p.n tr.memory (tr.indices 126020)=(fun i=>star (readVector p.n g.memory (g.indices 110013) i)):=by
    rw [iR,NLAIndividualAllocatedDirectionsState.vector_prefix p.n _ _ _ _ cs mem,cy]
  obtain ⟨c,last,ec,hc,cc,col⟩:=allocated_columns {tr with pc:=0} rfl p.n nd (by have:=p.order;omega)
    (by change tr.indices 110012+_≤_;rw [iL];exact stL.trans grow)
    (by change tr.indices 126020+_≤_;rw [iR];exact cs.trans grow)
    (by intro i;change readVector p.n tr.memory _ i≠0 ∧ readVector p.n tr.memory _ i≠0
        rw [eqL,eqR];exact ⟨(nonzero i).1,by simpa using (nonzero i).2⟩)
  rw [bEq,fEq] at mb
  rw [eEq,fEq] at me
  refine ⟨a,c,tr,last,ex,hx,ec,hc,ca,cc,col,eqL.trans left,?_,reg,back,s1,s2,mem,ix,mb,me⟩
  rw [eqR,right]
end NLARootIndividualReference
end
