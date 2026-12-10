module

public import SpectralRegularisation.Implementation.RootTerminalFastPublicationWork
public import SpectralRegularisation.Implementation.RootAssemblyLiteralTerminalChildWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootDepthTwo
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootTerminalDirection
  NLARootIndividualReference NLARootRecurrentSelector NLARootReferenceContinuation
  NLARootInstalledReturnAnalysis NLARootTerminalClock NLARootGeneralGenerator NLAExternalUniformMatrixBackend
  NLARootInstalledPublication NLARootAssemblyFirstPublicLayout NLARootTerminalContinuation NLARootTerminalCompact
open scoped Matrix.Norms.L2Operator BigOperators

theorem fast_literal_terminal_child {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C):
    ∃ (code:Program) (K D:ℝ),0<K ∧ 0<D ∧
    ∀ (d:ℕ) (A:CMatrix d) (δ:ℝ),2≤d → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (L initTicks loopTicks u k:ℕ) (f:MachineState),
      execute code (u+1+k) (initialState d A δ)=some f ∧ Halted code f ∧
      CorrectOutput A δ ((2:ℝ)^100) (decodeOutput d f.memory) ∧ Quantities A δ (decodeOutput d f.memory) L ∧
      (initTicks:ℝ)≤K*(d:ℝ)^3*(Real.log ((d:ℝ)/δ))^12+(seedInitCost d L+200*(L+1)+11:ℕ) ∧
      loopTicks≤polynomialLoopCoefficient q R be C*(d+1)^4*L^12 ∧
      u≤2*(initTicks+1+loopTicks)+6*NLALiteralInputCopy.length d+38 ∧ (k:ℝ)≤D*(d:ℝ)^3:=by
  obtain ⟨pre,K,hK,entry⟩:=literal_depth_two_entry
  obtain ⟨suf,D,hD,publish⟩:=fast_terminal_loop_publication sch hq be adopt
  let lp:=NLARootTerminalLoop.program (pricedBody (fastLoopAdvance sch be))
  refine ⟨sequenceProgram (fixedProgram (sequenceProgram pre lp)) suf,K,D,hK,hD,?_⟩
  intro d A δ hd normA pos half
  obtain ⟨p,dim,r,rad,base,t,b,pr,ex,hh,seed,cp,first⟩:=entry d A δ hd normA pos half
  subst d
  subst δ
  let z:=terminal p r rad
  have noFast:¬accelerated z:=by simp [z,terminal,accelerated]
  obtain ⟨u,k,v,f,run,done,ok,factors,cu,cv,ck⟩:=publish pre z A base t b ex hh seed noFast cp
  obtain ⟨mass,gap⟩:=explicit_terminal_factors factors
  exact ⟨p.L,t,v,u,k,f,run,done,ok,⟨p.level_positive,p.level_minimal,factors.perturbation_lt_third,mass,gap⟩,
    first,cv,cu,ck⟩
#print axioms fast_literal_terminal_child
end NLARootDepthTwo
end
