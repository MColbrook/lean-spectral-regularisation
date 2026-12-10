module

public import SpectralRegularisation.Implementation.RootIndividualPhaseToLiveWork
public import SpectralRegularisation.Implementation.RootIndividualFullChargeWork

@[expose] public section

/-! The retained matrix, proxy, inverse, basis and nodes are the arrays read
by the next selector. The same halted trace gives the potential increase and
a charged instruction bound. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1500
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootFirstIndividualUpdate NLARootFirstIndividualGain
  NLARootGeneralGenerator NLAUniformMatrixScheduler NLARootReferenceContinuation
  NLAMatrixMemoryRefinement
open scoped Matrix.Norms.L2Operator BigOperators

def installedStages {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) : List Program :=
  [NLARootFirstIndividualPenalty.program,NLARootFirstIndividualPencil.program,
   NLARootFirstIndividualPhase.program be,materializedProgram sch]
def installedSize {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  ((installedStages sch be).map List.length).sum
def installedProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) : Program :=
  chainCode (installedStages sch be) 0 (installedSize sch be) ++ [.halt]

theorem installed_end {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) (s : MachineState)
    (pc : s.pc = installedSize sch be) : Halted (installedProgram sch be) s := by
  have h:=instruction_at_prefix (chainCode (installedStages sch be) 0 (installedSize sch be)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,installedProgram,installedSize,pc] using h

def Installed (p : Parameters) (A : CMatrix p.n) (dir : MachineState) (z : ℂ) (out : MachineState) : Prop :=
  let B:=NLARootFirstIndividualPencil.B p.n dir
  let E:=((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir
  Materialized p (B+E) E out ∧ StoredSpans p.n out.indices ∧
  ‖physicalB p.n out-A‖<p.delta/2 ∧ ‖physicalB p.n out‖<2 ∧
  potential p ⟨B,0⟩+(∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight dir i:ℝ))/100 ≤
    potential p ⟨physicalB p.n out,physicalE p.n out⟩

theorem installed_pc {p : Parameters} {A : CMatrix p.n} {dir out : MachineState} {z : ℂ}
    (h : Installed p A dir z out) (k : ℕ) : Installed p A dir z {out with pc:=k} := by
  obtain ⟨m,spans,close,norm,gain⟩:=h
  exact ⟨materialized_pc m k,spans,close,norm,relocated_gain k gain⟩

attribute [local irreducible] materializedProgram materializedSize installedSize

theorem first_installed {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (ready : FastRetainedAdoption sch C)
    {p : Parameters} {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {sel dir : MachineState} {dt : ℕ}
    (h : NLARootFirstIndividualCall.Result p.n A0 δ seed p sel dir dt) (flag : sel.indices 120190=1) (normA : ‖A0‖≤1) :
    ∃ (t : ℕ) (out : MachineState) (z : ℂ),
      execute (installedProgram sch be) t {dir with pc:=0}=some out ∧ Halted (installedProgram sch be) out ∧
      (t:ℝ)≤referenceCost q R be C p.n p.L (dir.indices 31)+29+(18*p.n*p.n:ℕ) ∧ Installed p A0 dir z out := by
  obtain ⟨a,x,exa,hxa,ca,_,hx⟩:=NLARootFirstIndividualPenalty.program_correct _ _ _ _ _ _ _ _ h flag
  obtain ⟨b,y,exb,hyb,cb,hy⟩:=NLARootFirstIndividualPencil.program_correct _ _ _ _ _ _ _ _ _ hx
  obtain ⟨c,ar,ab,A,j,s,z,exc,hsc,cc,hs⟩:=NLARootFirstIndividualPhase.program_correct be _ _ _ _ _ _ _ _ _ _ hy
  obtain ⟨d,last,exd,hed,cd,m,spans,gain⟩:=materialize_live_from_phase sch hq ready hs normA
  let ts:=a+1+(b+1+(c+1+(d+1+0)))
  have trace : ChainExecution (installedStages sch be) {dir with pc:=0} ts last :=
    .cons _ _ _ x last a _ exa hxa (.cons _ _ x y last b _ exb hyb
      (.cons _ _ y s last c _ exc hsc (.cons _ [] s last last d 0 exd hed (.nil last))))
  have run:=NLARootChargedChainEndpoint.chain_executes (installedStages sch be) (installedSize sch be) (by simp [installedStages])
    {dir with pc:=0} last ts rfl (by exact trace)
  have ccb:=cc.trans (NLARootFirstIndividualPhase.actual_clock_bound be p.n ab A p.order hs.budgets.2.1 hs.budgets.2.2)
  have eqs:=phase_directions hs
  have trial:=(phase_geometry hs normA).1
  rw [←h.first_selection.parameter_delta] at trial
  have close:=corrected_trial_close p A0 _ _ trial m.small
  have norm:=corrected_trial_norm normA close
  have cancel (u v : CMatrix p.n) : u+(v-u)=v:=by abel
  rw [cancel] at close norm
  rw [eqs.1,eqs.2] at m
  rw [eqs.1] at gain
  have output : Installed p A0 dir z last:=⟨m,spans,close,norm,gain⟩
  let out:={last with pc:=installedSize sch be}
  refine ⟨ts,out,z,run,installed_end sch be out rfl,?_,installed_pc output _⟩
  have aa:=(Nat.cast_le (α:=ℝ)).2 ca
  have bb:=(Nat.cast_le (α:=ℝ)).2 cb
  dsimp only [ts,referenceCost]
  push_cast at cd ⊢
  linarith only [aa,bb,ccb,cd]

end NLARootIndividualReference
end
