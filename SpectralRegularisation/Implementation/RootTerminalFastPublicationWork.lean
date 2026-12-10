module

public import SpectralRegularisation.Implementation.RootTerminalUniformLoopWork
public import SpectralRegularisation.Implementation.RootAssemblyTerminalDecodedLoopWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootTerminalDirection
  NLARootIndividualReference NLAIndividualReferenceSelector NLARootRecurrentSelector NLARootReferenceContinuation
  NLARootInstalledReturnAnalysis NLARootTerminalClock NLARootGeneralGenerator NLAExternalUniformMatrixBackend
  NLARootInstalledPublication NLARootAssemblyFirstPublicLayout
open scoped Matrix.Norms.L2Operator BigOperators

theorem fast_terminal_loop_factors {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C)
    {p:Parameters} {A base:CMatrix p.n} (seed:TerminalSeed p A base) (trm:¬accelerated p)
    (j:ℕ) (s:MachineState) (cp:PricedCheckpoint p base j s) (pc:s.pc=0):
    ∃ (t:ℕ) (f:MachineState),execute (NLARootTerminalLoop.program (pricedBody (fastLoopAdvance sch be))) t s=some f ∧
      Halted (NLARootTerminalLoop.program (pricedBody (fastLoopAdvance sch be))) f ∧
      (CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A f) ∧ TerminalFactors p A (referenceOutput p.n A f)) ∧
      t≤(T p-j)*(polynomialBudget q R be C p.n p.L+3)+2:=by
  let body:=pricedBody (fastLoopAdvance sch be)
  have lt:=loop_checkpoint_bound seed cp.toLoopCheckpoint
  exact NLARootTerminalLoop.bounded_execution body (T p) (polynomialBudget q R be C p.n p.L) (PricedCheckpoint p base)
    (fun v=>CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A v) ∧ TerminalFactors p A (referenceOutput p.n A v))
    (fun k u h=>loop_checkpoint_bound seed h.toLoopCheckpoint)
    (fun k u h z=>⟨loop_checkpoint_done_terminal body seed h.toLoopCheckpoint z,checkpoint_terminal_factors body seed h.toLoopCheckpoint z⟩)
    (fast_terminal_body sch hq be adopt seed trm (polynomial_round_budget q R be C p)) (T p-j) j s (by omega) pc cp
#print axioms fast_terminal_loop_factors
end NLARootTerminalContinuation
end

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootTerminalDirection
  NLARootIndividualReference NLAIndividualReferenceSelector NLARootRecurrentSelector NLARootReferenceContinuation
  NLARootInstalledReturnAnalysis NLARootTerminalClock NLARootGeneralGenerator NLAExternalUniformMatrixBackend
  NLARootInstalledPublication NLARootAssemblyFirstPublicLayout
open scoped Matrix.Norms.L2Operator BigOperators

/-- A single fixed publication suffix decodes the completed terminal loop.
The three clocks count the input simulator, the actual updates, and publication. -/
theorem fast_terminal_loop_publication {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C):
    ∃ (suffix:Program) (D:ℝ),0<D ∧ ∀ (pre:Program) (p:Parameters) (A base:CMatrix p.n)
      (t:ℕ) (s:MachineState),execute pre t (initialState p.n A p.delta)=some s → Halted pre s →
      TerminalSeed p A base → ¬accelerated p → PricedCheckpoint p base 0 {s with pc:=0} →
      ∃ (u k loopTicks:ℕ) (final:MachineState),
        execute (sequenceProgram (fixedProgram (sequenceProgram pre (NLARootTerminalLoop.program (pricedBody (fastLoopAdvance sch be))))) suffix)
          (u+1+k) (initialState p.n A p.delta)=some final ∧
        Halted (sequenceProgram (fixedProgram (sequenceProgram pre (NLARootTerminalLoop.program (pricedBody (fastLoopAdvance sch be))))) suffix) final ∧
        CorrectOutput A p.delta ((2:ℝ)^100) (decodeOutput p.n final.memory) ∧
        TerminalFactors p A (decodeOutput p.n final.memory) ∧
        u≤2*(t+1+loopTicks)+6*NLALiteralInputCopy.length p.n+38 ∧
        loopTicks≤polynomialLoopCoefficient q R be C*(p.n+1)^4*p.L^12 ∧
        (k:ℝ)≤D*(p.n:ℝ)^3:=by
  obtain ⟨suffix,D,hD,publish⟩:=decoded_publication
  refine ⟨suffix,D,hD,?_⟩
  intro pre p A base t s first halt seed noFast cp
  obtain ⟨v,f,run,done,⟨ok,factors⟩,budget⟩:=fast_terminal_loop_factors sch hq be adopt seed noFast 0 {s with pc:=0} cp rfl
  let lp:=NLARootTerminalLoop.program (pricedBody (fastLoopAdvance sch be))
  have both:=execute_sequence pre lp _ s f t v first halt run
  have stop:=halted_sequence pre lp f done
  obtain ⟨u,k,w,final,_,_,_,_,pub,hh,cu,ck,decoded⟩:=publish (sequenceProgram pre lp) p.n A p.delta
    (t+1+v) _ (by have h:=p.order;omega) both stop
  change decodeOutput p.n final.memory=computedOutput p.n A f at decoded
  rw [computed_agrees A f ok] at decoded
  exact ⟨u,k,v,final,pub,hh,decoded.symm ▸ ok,decoded.symm ▸ factors,cu,budget.trans (fast_loop_clock q R be C p 0),ck⟩
#print axioms fast_terminal_loop_publication
end NLARootTerminalContinuation
end
