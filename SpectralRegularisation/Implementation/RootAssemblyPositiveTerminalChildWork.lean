module

public import SpectralRegularisation.Implementation.RootAssemblyLiteralTerminalChildWork
public import SpectralRegularisation.Implementation.RootAssemblyGeneralChildMeasuredWork
public import SpectralRegularisation.Implementation.RootAssemblyPositiveChildOutputWork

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

def Paid (q R:ℕ) (be:UniformBackend) (C K D:ℝ) (d:ℕ) (δ:ℝ) (elapsed:ℕ):Prop :=
  (d=1 → elapsed=17) ∧ (2≤d → ∃ L initTicks loopTicks u k:ℕ,elapsed=3+(u+1+k) ∧
    1≤L ∧ (∀ l:ℕ,l<L → (2:ℝ)^l<64*(d:ℝ)/δ) ∧
    (initTicks:ℝ)≤K*(d:ℝ)^3*(Real.log ((d:ℝ)/δ))^12+(seedInitCost d L+200*(L+1)+11:ℕ) ∧
    loopTicks≤(2^16*d^2*L)*(recursiveTerminalBudget q R be C d L+3)+2 ∧
    u≤2*(initTicks+1+loopTicks)+6*NLALiteralInputCopy.length d+38 ∧ (k:ℝ)≤D*(d:ℝ)^3)

def Post (d:ℕ) (A:CMatrix d) (δ:ℝ) (o:Output d):Prop :=
  (d=1 → o.perturbation=0 ∧ o.eigenbasis=1 ∧ o.inverseEigenbasis=1) ∧
  (2≤d → CorrectOutput A δ ((2:ℝ)^100) o ∧ ∃ L:ℕ,Quantities A δ o L)

theorem positive_terminal_child {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C):
    ∃ (child:Program) (K D:ℝ),0<K ∧ 0<D ∧
    ∀ (d:ℕ) (A:CMatrix d) (δ:ℝ),0<d → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (ticks:ℕ) (f:MachineState),execute child ticks (initialState d A δ)=some f ∧ Halted child f ∧
      Paid q R be C K D d δ ticks ∧ ChildOutput A δ (decodeOutput d f.memory) ∧ Post d A δ (decodeOutput d f.memory):=by
  obtain ⟨large,K,D,hK,hD,big⟩:=literal_terminal_child sch hq be adopt
  refine ⟨branch singleton large,K,D,hK,hD,?_⟩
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
    exact ⟨17,_,fork.1,fork.2,⟨fun _=>rfl,fun h=>by omega⟩,data,⟨fun _=>⟨zero,basis,inv⟩,fun h=>by omega⟩⟩
  · have largeD:2≤d:=by omega
    obtain ⟨L,t,v,u,k,f,ex,hl,ok,quant,ct,cv,cu,ck⟩:=big d A δ largeD normA hδ half
    have fork:=for_large singleton large (s:=initialState d A δ) rfl (by simpa [initialState] using largeD)
      (by simp [initialState]) ex hl
    exact ⟨_,_,fork.1,fork.2,⟨fun h=>False.elim (sm h),fun _=>⟨L,t,v,u,k,rfl,quant.level_positive,
      quant.level_minimal,ct,cv,cu,ck⟩⟩,child_output_of_correct ok,⟨fun h=>False.elim (sm h),fun _=>⟨ok,L,quant⟩⟩⟩
end NLARootDepthTwo
end
