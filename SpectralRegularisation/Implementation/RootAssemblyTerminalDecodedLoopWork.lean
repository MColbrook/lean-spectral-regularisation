module

public import SpectralRegularisation.Implementation.RootAssemblyTerminalOutputFactorsWork
public import SpectralRegularisation.Implementation.RootDecodeInstalledReferenceWork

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

theorem computed_agrees {n:ℕ} (A:CMatrix n) (s:MachineState) {δ C:ℝ}
    (correct:CorrectOutput A δ C (referenceOutput n A s)):
    computedOutput n A s=referenceOutput n A s:=by
  have diag:=correct.2.2.2.2.1
  change A+(physicalB n s-A)=_ at diag
  rw [show A+(physicalB n s-A)=physicalB n s by abel] at diag
  change physicalB n s=physicalX n s*diagonal (physicalValues n s)*physicalW n s at diag
  unfold computedOutput referenceOutput
  rw [←diag]

/-- A single fixed publication suffix decodes the completed terminal loop.
The three clocks count the input simulator, the actual updates, and publication. -/
theorem terminal_loop_publication {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C):
    ∃ (suffix:Program) (D:ℝ),0<D ∧ ∀ (pre:Program) (p:Parameters) (A base:CMatrix p.n)
      (t:ℕ) (s:MachineState),execute pre t (initialState p.n A p.delta)=some s → Halted pre s →
      TerminalSeed p A base → ¬accelerated p → PricedCheckpoint p base 0 {s with pc:=0} →
      ∃ (u k loopTicks:ℕ) (final:MachineState),
        execute (sequenceProgram (fixedProgram (sequenceProgram pre (NLARootTerminalLoop.program (pricedBody (loopAdvance sch be))))) suffix)
          (u+1+k) (initialState p.n A p.delta)=some final ∧
        Halted (sequenceProgram (fixedProgram (sequenceProgram pre (NLARootTerminalLoop.program (pricedBody (loopAdvance sch be))))) suffix) final ∧
        CorrectOutput A p.delta ((2:ℝ)^100) (decodeOutput p.n final.memory) ∧
        TerminalFactors p A (decodeOutput p.n final.memory) ∧
        u≤2*(t+1+loopTicks)+6*NLALiteralInputCopy.length p.n+38 ∧
        loopTicks≤T p*(recursiveTerminalBudget q R be C p.n p.L+3)+2 ∧
        (k:ℝ)≤D*(p.n:ℝ)^3:=by
  obtain ⟨suffix,D,hD,publish⟩:=decoded_publication
  refine ⟨suffix,D,hD,?_⟩
  intro pre p A base t s first halt seed noFast cp
  obtain ⟨v,f,run,done,⟨ok,factors⟩,budget⟩:=recursive_terminal_loop_factors sch hq be adopt seed noFast 0 {s with pc:=0} cp rfl
  let lp:=NLARootTerminalLoop.program (pricedBody (loopAdvance sch be))
  have both:=execute_sequence pre lp _ s f t v first halt run
  have stop:=halted_sequence pre lp f done
  obtain ⟨u,k,w,final,_,_,_,_,pub,hh,cu,ck,decoded⟩:=publish (sequenceProgram pre lp) p.n A p.delta
    (t+1+v) _ (by have h:=p.order;omega) both stop
  change decodeOutput p.n final.memory=computedOutput p.n A f at decoded
  rw [computed_agrees A f ok] at decoded
  exact ⟨u,k,v,final,pub,hh,decoded.symm ▸ ok,decoded.symm ▸ factors,cu,by simpa using budget,ck⟩
end NLARootTerminalContinuation
end
