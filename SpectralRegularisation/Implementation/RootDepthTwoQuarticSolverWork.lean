module

public import SpectralRegularisation.Implementation.RootDepthTwoUniformChildWork
public import SpectralRegularisation.Implementation.RootTerminalOriginalQuarticClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootDepthTwo
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootGeneralGenerator NLAExternalUniformMatrixBackend NLARootTerminalClock
open scoped Matrix.Norms.L2Operator BigOperators

/-- Uniform quartic time for the physically initialized depth-two call, with
all seven decoded clauses and the two sharpened recursive factor estimates. -/
theorem depth_two_quartic_solver {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C):
    ∃ (code:Program) (K:ℝ),0<K ∧
    ∀ (d:ℕ) (A:CMatrix d) (δ:ℝ),2≤d → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (L ticks:ℕ) (f:MachineState),
      execute code ticks (initialState d A δ)=some f ∧ Halted code f ∧
      CorrectOutput A δ ((2:ℝ)^100) (decodeOutput d f.memory) ∧ Quantities A δ (decodeOutput d f.memory) L ∧
      (ticks:ℝ)≤K*(d:ℝ)^4*(Real.log ((d:ℝ)/δ))^12:=by
  obtain ⟨code,K,D,hK,hD,whole⟩:=fast_literal_terminal_child sch hq be adopt
  let c:=polynomialLoopCoefficient q R be C
  let V:=2*K+(8100000+2*(c:ℝ)+D)*quarticLogConstant
  have qpos : 0<quarticLogConstant:=by unfold quarticLogConstant;positivity
  have vp : 0<V:=by dsimp only [V];positivity
  refine ⟨code,V,vp,?_⟩
  intro d A δ hd normA pos half
  obtain ⟨L,a,b,u,k,f,run,stop,ok,sharp,init,loop,src,suf⟩:=whole d A δ hd normA pos half
  have bound:=price_public_terminal K D hK.le hD.le c d L a b u k δ pos half hd
    sharp.level_positive sharp.level_minimal init loop src suf
  exact ⟨L,_,f,run,stop,ok,sharp,bound⟩

#print axioms depth_two_quartic_solver
end NLARootDepthTwo
end
