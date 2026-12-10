module

public import SpectralRegularisation.Implementation.RootFirstIndividualUpdateAdvanceWork
public import SpectralRegularisation.Implementation.RootFirstIndividualSourceGainWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! A fixed four-stage continuation of the first individual branch. The potential
gain, proxy and disjointness belong to the two matrices actually written. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootFirstIndividualUpdate
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLARootLocalStagePotential
  NLAUniformMatrixScheduler NLAExternalUniformMatrixBackend NLARootFirstIndividualGain
open scoped Matrix.Norms.L2Operator BigOperators

def stepSources {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) : List Program :=
  [NLARootFirstIndividualPenalty.program,NLARootFirstIndividualPencil.program,
   NLARootFirstIndividualPhase.program be,pairProgram sch]

def stepSize {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  ((stepSources sch be).map List.length).sum

def stepProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) : Program :=
  chainCode (stepSources sch be) 0 (stepSize sch be)++[.halt]

theorem halt_step {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend)
    (s : MachineState) (pc : s.pc=stepSize sch be) : Halted (stepProgram sch be) s := by
  have h:=instruction_at_prefix (chainCode (stepSources sch be) 0 (stepSize sch be)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,stepProgram,stepSize,pc] using h

theorem individual_step {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {p : Parameters} {A0 : CMatrix p.n} {δ : ℝ} {seed : Program}
    {selected directions : MachineState} {dt : ℕ}
    (h : NLARootFirstIndividualCall.Result p.n A0 δ seed p selected directions dt) (flag : selected.indices 120190=1) :
    ∃ (t : ℕ) (f : MachineState) (z : ℂ),execute (stepProgram sch be) t {directions with pc:=0}=some f ∧
      Halted (stepProgram sch be) f ∧
      (t:ℝ) ≤ 4+(NLARootFirstIndividualPenalty.clock p.n:ℝ)+(NLARootFirstIndividualPencil.clock p.n:ℝ)+
        NLARootFirstIndividualPhase.absorptionConstant be*NLARootFirstIndividualPhase.rate p.n+
        (29+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(p.n+1)^2:ℕ) ∧
      f.indices 0=p.n ∧ f.indices 127205+2*(p.n*p.n)≤f.indices 111013 ∧ f.indices 111013+2*(p.n*p.n)≤f.indices 31 ∧
      let B:=readMatrix f.memory (f.indices 127205) p.n
      let E:=readMatrix f.memory (f.indices 111013) p.n
      let B0:=NLARootFirstIndividualPencil.B p.n directions
      let F:=NLARootFirstIndividualPencil.F p.n directions
      B=B0+((p.radius:ℂ)*z) • F ∧ E=((p.radius:ℂ)*z) • F ∧ B-E=B0 ∧ B.charpoly.Separable ∧
        (∀ i,¬B.charpoly.IsRoot (NLARootLiteralFirstSelection.nodes p.n directions i)) ∧
        potential p ⟨B0,0⟩+(∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight directions i:ℝ))/100 ≤
          potential p ⟨B,E⟩ := by
  obtain ⟨a,x,exa,hxa,ca,_,hx⟩:=NLARootFirstIndividualPenalty.program_correct _ _ _ _ _ _ _ _ h flag
  obtain ⟨b,y,exb,hyb,cb,hy⟩:=NLARootFirstIndividualPencil.program_correct _ _ _ _ _ _ _ _ _ hx
  obtain ⟨c,ar,ab,A,j,s,z,exc,hsc,cc,hs⟩:=NLARootFirstIndividualPhase.program_correct be _ _ _ _ _ _ _ _ _ _ hy
  obtain ⟨d,e,exd,hed,cd,ed,_,mid,hi,_,eb,ee,sub,sim,_,avoid⟩:=advance_from_phase sch hq hs
  let ts:=a+1+(b+1+(c+1+(d+1+0)))
  have trace : ChainExecution (stepSources sch be) {directions with pc:=0} ts e :=
    .cons _ _ _ x e a _ exa hxa (.cons _ _ x y e b _ exb hyb
      (.cons _ _ y s e c _ exc hsc (.cons _ [] s e e d 0 exd hed (.nil e))))
  have run:=NLARootChargedChainEndpoint.chain_executes (stepSources sch be) (stepSize sch be) (by simp [stepSources])
    {directions with pc:=0} e ts rfl (by exact trace)
  have cost:=NLARootFirstIndividualPhase.actual_clock_bound be p.n ab A p.order hs.budgets.2.1 hs.budgets.2.2
  have cr:=cc.trans cost
  have dd:=phase_directions hs
  have nodes : NLARootLiteralFirstSelection.nodes p.n x=NLARootLiteralFirstSelection.nodes p.n directions := by
    have ptr:=hx.high_indices 120004 (by decide) (Or.inr (by decide)) (Or.inl (by decide))
    funext i
    unfold NLARootLiteralFirstSelection.nodes
    rw [ptr]
    apply Complex.ext
    · apply hx.memory _ (Or.inl _);have:=h.reference.nodes_span;have:=i.isLt;omega
    · apply hx.memory _ (Or.inl _);have:=h.reference.nodes_span;have:=i.isLt;omega
  let f:={e with pc:=stepSize sch be}
  refine ⟨ts,f,z,run,halt_step sch be _ rfl,?_,ed,mid,hi,?_,?_,?_,sim,?_,?_⟩
  · have a':=(Nat.cast_le (α:=ℝ)).2 ca
    have b':=(Nat.cast_le (α:=ℝ)).2 cb
    have d':=(Nat.cast_le (α:=ℝ)).2 cd
    dsimp only [ts]
    push_cast
    push_cast at d'
    linarith only [a',b',cr,d']
  · rw [dd.1,dd.2] at eb;exact eb
  · rw [dd.2] at ee;exact ee
  · exact sub.trans dd.1
  · rw [nodes] at avoid;exact avoid
  · have gain:=retained_phase_gain hs
    change potential p ⟨NLARootFirstIndividualPencil.B p.n y,0⟩+_ ≤ potential p
      ⟨NLARootFirstIndividualPencil.B p.n y+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n y,
        0+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n y⟩ at gain
    rw [zero_add,←eb,←ee,dd.1] at gain
    exact gain

end NLARootFirstIndividualUpdate
end
