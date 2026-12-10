module

public import SpectralRegularisation.Implementation.RootGeneralTerminalAdvanceWork
public import SpectralRegularisation.Implementation.RootGeneralTerminalDoneWork
public import SpectralRegularisation.Implementation.RootTerminalAdvanceBudgetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend NLARootLocalStagePotential
  NLARootGeneralGenerator NLARootIndividualReference NLARootTerminalClock
open scoped Matrix.Norms.L2Operator

def recursiveTerminalBudget (q R : ℕ) (be : UniformBackend) (C : ℝ) (n L : ℕ) : ℕ :=
  ⌈advanceCoefficient q R be C n+(extraRoundCost n 1:ℝ)⌉₊*L^8

theorem recursive_terminal_body {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} (seed : TerminalSeed p A base) (trm : ¬accelerated p)
    (j : ℕ) (s : MachineState) (cp : PricedCheckpoint p base j s) (bad : s.indices 114013≠0) :
    ∃ (t : ℕ) (f : MachineState),execute (pricedBody (loopAdvance sch be)) t (NLARootTerminalLoop.ready s)=some f ∧
      Halted (pricedBody (loopAdvance sch be)) f ∧ t≤recursiveTerminalBudget q R be C p.n p.L ∧
      PricedCheckpoint p base (j+1) (NLARootTerminalLoop.ready f) := by
  let ready:=NLARootTerminalLoop.ready s
  have hr:=priced_checkpoint_ready cp
  have b : ready.indices 114013≠0:=by simpa [ready,NLARootTerminalLoop.ready,Function.update_apply] using bad
  obtain ⟨t,amp,bud,g,trial,proxy,ex,halt,mat,sp,well,lg,a,pad,cost⟩:=
    loop_advance_charge_trace_terminal sch hq be adopt seed trm j ready hr.toLoopCheckpoint b
  obtain ⟨_,_,_,_,_,_,_,_,params⟩:=hr.toLoopCheckpoint.witness
  obtain ⟨v,f,ev,hv,cv,cp'⟩:=priced_advance_and_scan seed ex halt params mat sp well lg
  refine ⟨v,f,ev,hv,?_,priced_checkpoint_ready cp'⟩
  have tc:=cost.trans (advance_clock_bound be C p a pad hr.frontier)
  have ec : (extraRoundCost p.n p.L:ℝ)≤(extraRoundCost p.n 1:ℝ)*(p.L:ℝ)^8:=by exact_mod_cast extra_round_cost p.n p.L p.level_positive
  have paid : (v:ℝ)≤(t:ℝ)+(extraRoundCost p.n p.L:ℝ):=by exact_mod_cast cv
  let B:=⌈advanceCoefficient q R be C p.n+(extraRoundCost p.n 1:ℝ)⌉₊
  have total : (v:ℝ)≤(B:ℝ)*(p.L:ℝ)^8:=calc
    _ ≤ advanceCoefficient q R be C p.n*(p.L:ℝ)^8+(extraRoundCost p.n 1:ℝ)*(p.L:ℝ)^8 := paid.trans (add_le_add tc ec)
    _ = (advanceCoefficient q R be C p.n+(extraRoundCost p.n 1:ℝ))*(p.L:ℝ)^8 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  exact_mod_cast total

theorem recursive_terminal_loop {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} (seed : TerminalSeed p A base) (trm : ¬accelerated p)
    (j : ℕ) (s : MachineState) (cp : PricedCheckpoint p base j s) (pc : s.pc=0) :
    ∃ (t : ℕ) (f : MachineState),execute (NLARootTerminalLoop.program (pricedBody (loopAdvance sch be))) t s=some f ∧
      Halted (NLARootTerminalLoop.program (pricedBody (loopAdvance sch be))) f ∧
      CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A f) ∧
      t≤(T p-j)*(recursiveTerminalBudget q R be C p.n p.L+3)+2 := by
  let body:=pricedBody (loopAdvance sch be)
  have lt:=loop_checkpoint_bound seed cp.toLoopCheckpoint
  exact NLARootTerminalLoop.bounded_execution body (T p) (recursiveTerminalBudget q R be C p.n p.L)
    (PricedCheckpoint p base) (fun v=>CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A v))
    (fun k u h=>loop_checkpoint_bound seed h.toLoopCheckpoint)
    (fun k u h z=>loop_checkpoint_done_terminal body seed h.toLoopCheckpoint z)
    (recursive_terminal_body sch hq be adopt seed trm) (T p-j) j s (by omega) pc cp

#print axioms recursive_terminal_body
#print axioms recursive_terminal_loop
end NLARootTerminalContinuation
end
