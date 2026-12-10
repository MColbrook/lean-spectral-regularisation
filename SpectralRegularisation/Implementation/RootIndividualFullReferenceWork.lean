module

public import SpectralRegularisation.Implementation.RootIndividualActualAdoptionWork
public import SpectralRegularisation.Implementation.RootIndividualCorrectionDistanceWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPhysicalGainWork

@[expose] public section

/-! Starting at the selector's stored direction vectors, this single
charged execution goes all the way through adoption of the corrected
basis. Its values, inverse and two correction factors are decoded at
addresses in the final state. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend NLARootLocalStagePotential
  NLARootFirstIndividualUpdate NLARootFirstIndividualGain NLARootGeneralGenerator
  NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct NLARootGeneralInverse
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement

open scoped Matrix.Norms.L2Operator BigOperators

def firstStages {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) : List Program :=
  [NLARootFirstIndividualPenalty.program,NLARootFirstIndividualPencil.program,
   NLARootFirstIndividualPhase.program be,afterPhaseProgram sch]

def firstSize {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  ((firstStages sch be).map List.length).sum

def firstProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) : Program :=
  chainCode (firstStages sch be) 0 (firstSize sch be)++[.halt]

theorem first_end {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) (s : MachineState)
    (pc : s.pc=firstSize sch be) : Halted (firstProgram sch be) s := by
  have h:=instruction_at_prefix (chainCode (firstStages sch be) 0 (firstSize sch be)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,firstProgram,firstSize,pc] using h

def firstCost (q R : ℕ) (be : UniformBackend) (C : ℝ) (n : ℕ) (w : MachineState) : ℝ :=
  99+(NLARootFirstIndividualPenalty.clock n:ℝ)+(NLARootFirstIndividualPencil.clock n:ℝ)+
    NLARootFirstIndividualPhase.absorptionConstant be*NLARootFirstIndividualPhase.rate n+
    (2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(n+1)^2:ℕ)+
    (2*NLAVectorNormalizationProgram.clock n:ℕ)+NLARootAdoptionRoot.timeBudget {w with pc:=0}+
    C*(adoptionEnvelope n 1+cofactorWeight n 1)

def FirstOutput (p : Parameters) (A0 : CMatrix p.n) (dir : MachineState) (z : ℂ)
    (idx : ℕ→ℕ) (mem : ℕ→ℝ) : Prop :=
  let B:=NLARootFirstIndividualPencil.B p.n dir
  let E:=((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir
  let X:=rawMatrix mem (idx 129011) p.n p.n
  let W:=rawMatrix mem (idx (128000+45)) p.n p.n
  let Δ:=rawMatrix mem (idx (128000+53)) p.n p.n
  let val:=vectorWords p.n mem (idx 129007)
  idx 129000=p.n ∧ Δ=rawMatrix mem (idx (128000+47)) p.n 1 * rawMatrix mem (idx (128000+52)) 1 p.n ∧
    W*X=1 ∧ X*W=1 ∧ B+E+Δ=X*diagonal val*W ∧ Function.Injective val ∧ (B+E+Δ).charpoly.Separable ∧
    frob Δ≤eta p ∧ Δ.rank≤1 ∧ ‖B+E+Δ-A0‖<p.delta/2 ∧ ‖B+E+Δ‖<2 ∧
    potential p ⟨B,0⟩+(∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight dir i:ℝ))/100 ≤ potential p ⟨B+E+Δ,E⟩

theorem first_correct {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (ready : FastRetainedAdoption sch C)
    {p : Parameters} {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {sel dir : MachineState} {dt : ℕ}
    (h : NLARootFirstIndividualCall.Result p.n A0 δ seed p sel dir dt) (flag : sel.indices 120190=1) (normA : ‖A0‖≤1) :
    ∃ (t : ℕ) (w out : MachineState) (z : ℂ),
      execute (firstProgram sch be) t {dir with pc:=0}=some out ∧ Halted (firstProgram sch be) out ∧
      (t:ℝ)≤firstCost q R be C p.n w ∧ w.indices 0=p.n ∧ w.indices 1=1 ∧ w.indices 91010=p.L ∧
      FirstOutput p A0 dir z out.indices out.memory := by
  obtain ⟨a,x,exa,hxa,ca,_,hx⟩:=NLARootFirstIndividualPenalty.program_correct _ _ _ _ _ _ _ _ h flag
  obtain ⟨b,y,exb,hyb,cb,hy⟩:=NLARootFirstIndividualPencil.program_correct _ _ _ _ _ _ _ _ _ hx
  obtain ⟨c,ar,ab,A,j,s,z,exc,hsc,cc,hs⟩:=NLARootFirstIndividualPhase.program_correct be _ _ _ _ _ _ _ _ _ _ hy
  obtain ⟨d,w,rt,last,exd,hed,cd,dim,width,level,ord,_,fac,wx,xw,diag,tiny,rank,inj,simple,gain⟩:=
    after_phase sch hq ready hs normA
  let ts:=a+1+(b+1+(c+1+(d+1+0)))
  have trace : ChainExecution (firstStages sch be) {dir with pc:=0} ts last :=
    .cons _ _ _ x last a _ exa hxa (.cons _ _ x y last b _ exb hyb
      (.cons _ _ y s last c _ exc hsc (.cons _ [] s last last d 0 exd hed (.nil last))))
  have run:=NLARootChargedChainEndpoint.chain_executes (firstStages sch be) (firstSize sch be) (by simp [firstStages])
    {dir with pc:=0} last ts rfl (by exact trace)
  have ccb:=cc.trans (NLARootFirstIndividualPhase.actual_clock_bound be p.n ab A p.order hs.budgets.2.1 hs.budgets.2.2)
  have eqs:=phase_directions hs
  have trial := (phase_geometry hs normA).1
  rw [←h.first_selection.parameter_delta] at trial
  have close:=corrected_trial_close p A0 _ _ trial tiny
  have norm :=corrected_trial_norm normA close
  rw [eqs.1,eqs.2] at diag simple close norm gain
  let out:={last with pc:=firstSize sch be}
  refine ⟨ts,w,out,z,run,first_end sch be out rfl,?_,dim,width,level,?_⟩
  · have aa:=(Nat.cast_le (α:=ℝ)).2 ca
    have bb:=(Nat.cast_le (α:=ℝ)).2 cb
    dsimp only [ts,firstCost]
    push_cast at cd ⊢
    linarith only [aa,bb,ccb,cd]
  · dsimp only [FirstOutput,out]
    exact ⟨ord,fac,wx,xw,diag,inj,simple,tiny,rank,close,norm,gain⟩

end NLARootIndividualReference
end
