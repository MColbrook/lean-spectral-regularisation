module

public import SpectralRegularisation.Implementation.RootDepthTwoQuarticSolverWork
public import SpectralRegularisation.Implementation.RootAssemblyPositiveTerminalChildWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootDepthTwo
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootTerminalDirection
  NLARootIndividualReference NLARootTerminalClock NLARootGeneralGenerator NLAExternalUniformMatrixBackend
  NLARootTerminalContinuation NLARootTerminalCompact NLARootAssemblySingleton NLARootAssemblyOrderFork
open scoped Matrix.Norms.L2Operator BigOperators

def QuarticPaid (K:ℝ) (d:ℕ) (δ:ℝ) (ticks:ℕ):Prop :=
  (ticks:ℝ)≤20+K*(d:ℝ)^4*(Real.log ((d:ℝ)/δ))^12

theorem positive_quartic_solver {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C):
    ∃ (child:Program) (K:ℝ),0<K ∧
    ∀ (d:ℕ) (A:CMatrix d) (δ:ℝ),0<d → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (ticks:ℕ) (f:MachineState),execute child ticks (initialState d A δ)=some f ∧ Halted child f ∧
      QuarticPaid K d δ ticks ∧ ChildOutput A δ (decodeOutput d f.memory) ∧ Post d A δ (decodeOutput d f.memory):=by
  obtain ⟨large,K,hK,big⟩:=depth_two_quartic_solver sch hq be adopt
  refine ⟨branch singleton large,K,hK,?_⟩
  intro d A δ pos normA hδ half
  by_cases sm:d=1
  · subst d
    let s:=initialState 1 A δ
    obtain ⟨run,halt,zero,basis,inv,_,inj,diag⟩:=checked A δ
    have fork:=for_small singleton large (s:=s) (f:=saved s) rfl (by change 1<2;decide) (by simp [s,initialState]) run halt
    have data:ChildOutput A δ (decodeOutput 1 (saved s).memory):=by
      refine ⟨?_,inj,?_,?_,diag⟩
      · rw [zero,norm_zero];exact hδ
      · rw [basis,inv,one_mul]
      · rw [basis,inv,one_mul]
    exact ⟨17,_,fork.1,fork.2,by
      dsimp [QuarticPaid]
      have nonneg:0≤K*(1:ℝ)^4*(Real.log ((1:ℝ)/δ))^12:=by positivity
      norm_num at nonneg ⊢
      linarith only [nonneg],data,⟨fun _=>⟨zero,basis,inv⟩,fun h=>by omega⟩⟩
  · have largeD:2≤d:=by omega
    obtain ⟨L,t,f,ex,hl,ok,quant,paid⟩:=big d A δ largeD normA hδ half
    have fork:=for_large singleton large (s:=initialState d A δ) rfl (by simpa [initialState] using largeD)
      (by simp [initialState]) ex hl
    have price:QuarticPaid K d δ (3+t):=by dsimp [QuarticPaid];push_cast;linarith only [paid]
    exact ⟨_,_,fork.1,fork.2,price,child_output_of_correct ok,⟨fun h=>False.elim (sm h),fun _=>⟨ok,L,quant⟩⟩⟩
end NLARootDepthTwo
end
