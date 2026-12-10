module

public import SpectralRegularisation.Implementation.RootTerminalFastAdvanceWork
public import SpectralRegularisation.Implementation.RootRecursiveTerminalLoopWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend NLARootLocalStagePotential
  NLARootGeneralGenerator NLARootIndividualReference NLARootTerminalClock NLARootTerminalCompact
open scoped Matrix.Norms.L2Operator

def fastPhaseCoefficient (be : UniformBackend) : ℝ :=
  81*NLARootFirstIndividualPhase.absorptionConstant be+4*33^2*((2:ℝ)^24)^2*variablePhaseConstant

/-- Only the scalar inequality remains as an argument. The program itself acts
on the actual installed arrays and owns every compacted scan and correction. -/
def FastRoundBudget (q R : ℕ) (be : UniformBackend) (C : ℝ) (p : Parameters) (B : ℕ) : Prop :=
  ∀ f, f≤scanFrontCap p.n p.L (compactEnd p.n) →
    fastAdvanceFixed q R C p+fastPhaseCoefficient be*((p.n:ℝ)+1)^2*(p.L:ℝ)^4+
      rootCharge p.n p.L (advanceFront q R p.n f)+(extraRoundCost p.n p.L:ℝ)≤(B:ℝ)

theorem fast_terminal_body {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} (seed : TerminalSeed p A base) (trm : ¬accelerated p)
    {B : ℕ} (budget : FastRoundBudget q R be C p B)
    (j : ℕ) (s : MachineState) (cp : PricedCheckpoint p base j s) (bad : s.indices 114013≠0) :
    ∃ (t : ℕ) (f : MachineState),execute (pricedBody (fastLoopAdvance sch be)) t (NLARootTerminalLoop.ready s)=some f ∧
      Halted (pricedBody (fastLoopAdvance sch be)) f ∧ t≤B ∧ PricedCheckpoint p base (j+1) (NLARootTerminalLoop.ready f) := by
  let ready:=NLARootTerminalLoop.ready s
  have hr:=priced_checkpoint_ready cp
  have b : ready.indices 114013≠0:=by simpa [ready,NLARootTerminalLoop.ready,Function.update_apply] using bad
  obtain ⟨t,amp,bud,g,trial,proxy,ex,halt,mat,sp,well,lg,a,pad,cost⟩:=
    fast_advance_charge_trace sch hq be adopt seed trm j ready hr.toLoopCheckpoint b
  obtain ⟨_,_,_,_,_,_,_,_,params⟩:=hr.toLoopCheckpoint.witness
  obtain ⟨v,f,ev,hv,cv,cp'⟩:=priced_advance_and_scan seed ex halt params mat sp well lg
  refine ⟨v,f,ev,hv,?_,priced_checkpoint_ready cp'⟩
  have paid : (v:ℝ)≤(t:ℝ)+(extraRoundCost p.n p.L:ℝ):=by exact_mod_cast cv
  have phase : NLARootFirstIndividualPhase.clock be p.n amp bud≤fastPhaseCoefficient be*((p.n:ℝ)+1)^2*(p.L:ℝ)^4:=
    original_round_phase_clock be p a pad
  have total:=budget (ready.indices 31) hr.frontier
  exact_mod_cast (show (v:ℝ)≤(B:ℝ) by linarith only [paid,cost,phase,total])

theorem fast_terminal_loop {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} (seed : TerminalSeed p A base) (trm : ¬accelerated p)
    {B : ℕ} (budget : FastRoundBudget q R be C p B)
    (j : ℕ) (s : MachineState) (cp : PricedCheckpoint p base j s) (pc : s.pc=0) :
    ∃ (t : ℕ) (f : MachineState),execute (NLARootTerminalLoop.program (pricedBody (fastLoopAdvance sch be))) t s=some f ∧
      Halted (NLARootTerminalLoop.program (pricedBody (fastLoopAdvance sch be))) f ∧
      CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A f) ∧
      t≤(T p-j)*(B+3)+2 := by
  let body:=pricedBody (fastLoopAdvance sch be)
  have lt:=loop_checkpoint_bound seed cp.toLoopCheckpoint
  exact NLARootTerminalLoop.bounded_execution body (T p) B
    (PricedCheckpoint p base) (fun v=>CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A v))
    (fun k u h=>loop_checkpoint_bound seed h.toLoopCheckpoint)
    (fun k u h z=>loop_checkpoint_done_terminal body seed h.toLoopCheckpoint z)
    (fast_terminal_body sch hq be adopt seed trm budget) (T p-j) j s (by omega) pc cp

#print axioms fast_terminal_body
#print axioms fast_terminal_loop
end NLARootTerminalContinuation
end
