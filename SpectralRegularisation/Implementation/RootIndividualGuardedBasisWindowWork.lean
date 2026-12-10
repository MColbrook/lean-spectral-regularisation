module

public import SpectralRegularisation.Implementation.RootReferenceInverseDyadicWork
public import SpectralRegularisation.Implementation.RootIndividualPhaseBasisWindowWork
public import SpectralRegularisation.Implementation.RootReselectInstalledWork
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

attribute [local irreducible] materializedProgram materializedSize installedSize

open NLARootTerminalContinuation NLARootSelectorParameters

theorem first_installed_basis {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (ready : FastRetainedAdoption sch C)
    {p : Parameters} {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {sel dir : MachineState} {dt : ℕ}
    (h : NLARootFirstIndividualCall.Result p.n A0 δ seed p sel dir dt) (flag : sel.indices 120190=1) (normA : ‖A0‖≤1) :
    ∃ (t : ℕ) (out : MachineState),
      execute (installedProgram sch be) t {dir with pc:=0}=some out ∧ Halted (installedProgram sch be) out ∧
      InstalledNorms p out := by
  obtain ⟨a,x,exa,hxa,ca,_,hx⟩:=NLARootFirstIndividualPenalty.program_correct _ _ _ _ _ _ _ _ h flag
  obtain ⟨b,y,exb,hyb,cb,hy⟩:=NLARootFirstIndividualPencil.program_correct _ _ _ _ _ _ _ _ _ hx
  obtain ⟨c,ar,ab,A,j,s,z,exc,hsc,cc,hs⟩:=NLARootFirstIndividualPhase.program_correct be _ _ _ _ _ _ _ _ _ _ hy
  obtain ⟨d,last,exd,hed,fit⟩:=materialize_norms_from_phase sch hq ready hs normA
  let ts:=a+1+(b+1+(c+1+(d+1+0)))
  have trace : ChainExecution (installedStages sch be) {dir with pc:=0} ts last :=
    .cons _ _ _ x last a _ exa hxa (.cons _ _ x y last b _ exb hyb
      (.cons _ _ y s last c _ exc hsc (.cons _ [] s last last d 0 exd hed (.nil last))))
  have run:=NLARootChargedChainEndpoint.chain_executes (installedStages sch be) (installedSize sch be) (by simp [installedStages])
    {dir with pc:=0} last ts rfl (by exact trace)
  let out:={last with pc:=installedSize sch be}
  exact ⟨ts,out,run,installed_end sch be out rfl,individual_materialized_norms_pc fit _⟩

theorem guarded_first_individual_basis {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (ready : FastRetainedAdoption sch C)
    {p : Parameters} {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {sel dir b : MachineState} {dt u : ℕ}
    (h : NLARootFirstIndividualCall.Result p.n A0 δ seed p sel dir dt) (flag : sel.indices 120190=1) (normA : ‖A0‖≤1)
    (eb : execute (guarded (installedProgram sch be)) u {dir with pc:=0}=some b)
    (hb : Halted (guarded (installedProgram sch be)) b) : InstalledNorms p b := by
  obtain ⟨t,a,ea,ha,fit⟩:=first_installed_basis sch hq be ready h flag normA
  obtain ⟨b',eb',hb',mem,_,_,_,_,ix⟩:=guarded_run (installedProgram sch be) dir a t ea ha
  have beq:=(execute_halted_trace_unique _ _ _ _ _ _ eb eb' hb hb').2
  rw [beq]
  have px : physicalX p.n b'=physicalX p.n a:=by
    unfold physicalX;rw [mem,ix 120002 (by decide) (by decide) (by decide)]
  have pw : physicalW p.n b'=physicalW p.n a:=by
    unfold physicalW;rw [mem,ix 120003 (by decide) (by decide) (by decide)]
  exact ⟨fun i=>px ▸ fit.columns i,pw ▸ fit.inverse⟩

theorem sharp_installed_individual_basis {p : Parameters} {A : CMatrix p.n} {dir b r f : MachineState} {z : ℂ}
    (h : SelectedAgain p A dir z b r f) (norms : InstalledNorms p b) :
    ‖physicalW p.n b‖≤(2:ℝ)^(referenceInverseBits p) ∧ (2:ℝ)^(referenceInverseBits p)≤H p := by
  let m:=h.installed.1
  exact inverse_dyadic p _ _ _ _ m.left_inverse m.diagonalization m.injective h.installed.2.2.2.1.le h.discr.le (fun i=>(norms.columns i).1)
end NLARootIndividualReference
end
