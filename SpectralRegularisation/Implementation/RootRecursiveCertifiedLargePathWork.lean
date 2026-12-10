module

public import SpectralRegularisation.Implementation.RootRecursiveCertifiedDerivativeWork
public import SpectralRegularisation.Implementation.RootLargeRecoveryHandoffWork
public import SpectralRegularisation.Implementation.RootRecursiveChainPlacementWork

@[expose] public section

/-! SAME fixed4/2 large-query/factor-prefix code. The actual derivative child
time/certificate is retained, and every other actual instruction is charged
to largeOverheadBound. Child Profile and global envelope obligations remain
explicit. Reuses the checked large-path proof with zero repeated proof credit.
No whole-recursion clock or manuscript Main claim is supplied here. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveCertifiedLargePath
open NLARootRecursiveCertifiedContract NLARootRecursionTreeBound
  NLARootRecursiveCertifiedDerivative NLARootRecursiveFrames
  NLARootDerivativePreparationExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAUniformMatrixScheduler NLARootRecursiveContract NLARootRecursiveCoreProgram
  NLARootRecursiveBasePath NLARootRecursiveChainPlacement NLARootRecursiveDerivativePath
  NLARootSplitNumerics NLARootPrecisionProgram

def largeOverheadBound (m bits source arena top phase : ℕ) : ℝ :=
  ((preparationClock m bits+
    NLARootDerivativeReturnExecution.returnClock
      (savedWords m bits source arena top phase (precisionB m bits)
        (derivativeDegree m) (NLAHighDerivativeSetup.outputBase m arena)
        (NLAHighDerivativeSetup.workspaceEnd m arena)
        (childExponent m (derivativeDegree m) (dilation m) bits))+
    NLALargeAnnulusOuterExecution.outerClock 4 m (precisionB m bits) (derivativeDegree m)+11:ℕ):ℝ)+
    NLARootLargeRecoveryHandoff.recoveryClock m bits

theorem large_path_certified (Profile : CallProfile) (D : ℝ) (m bits source arena : ℕ) (hm : 200<m)
    (ih : ∀ d,d<m → CertifiedSolvesDegree Profile D d)
    (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z,p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=label 4 2 6)
    (hM : initial.indices 0=m) (hBits : initial.indices 4500=bits)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hWords : ∀ i<m+1,readComplex initial.memory source i=p.coeff i)
    (hProfile : Profile (derivativeDegree m)
      (childExponent m (derivativeDegree m) (dilation m) bits)
      (NLAHighDerivativeSetup.outputBase m arena)
      (NLAHighDerivativeSetup.workspaceEnd m arena+18)
      (NLAHighDerivativeSetup.workspaceEnd m arena+18) 1) :
    ∃ ticks overhead derivative final k tag F c queryArena, ∃ outer : MachineState,
      execute fixedProgram ticks initial=some final ∧ final.pc=label 4 2 9 ∧
      ticks=overhead+derivative ∧ TraceTree D (derivativeDegree m) derivative ∧
      (overhead:ℝ)≤largeOverheadBound m bits source arena (initial.indices 5) (initial.indices 33000) ∧
      queryArena=NLAHighDerivativeSetup.workspaceEnd m arena+18+2*derivativeDegree m+
        4*derivativeDegree m*(derivativeDegree m+1) ∧
      NLARootLargeRecoveryHandoff.Output m bits source arena queryArena
        (initial.indices 5) (initial.indices 33000) k tag p F c {outer with pc:=0} final ∧
      arena ≤ queryArena ∧
      (∀ x,x<arena → final.memory x=initial.memory x) ∧
      (∀ i,40000 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨tp,ts,tt,child,tr,outer,hChild,hChildPc,hPreparationClock,hRouterClock,hTree,hReturn,hReturnHalt,hReturnPc,
    hChildCount,hChildSource,hChildFront,hReturnClock,hMeta,hSuccess,hCache,hPrecision,
    hMem,hIndex,hReal⟩:=
      large_preparation_and_child_certified Profile D m bits source arena hm ih p hp hDegree hUnit hSeparate
        initial hpc hM hBits hSource hArena hWords hProfile
  let tc:=tp+1+(ts+tt)
  let queryArena:=child.indices 20+4*derivativeDegree m*(derivativeDegree m+1)
  have hArenaBefore : arena≤queryArena := by
    dsimp [queryArena]
    rw [hChildFront]
    unfold NLAHighDerivativeSetup.workspaceEnd
    omega
  have hSuccess0 : NLALargeAnnulusOuterRound.Success 4 m (precisionB m bits) source queryArena p
      {outer with pc:=0} :=
    NLALargeAnnulusOuterCaller.success_pc_transfer 0 outer hSuccess
  obtain ⟨total,combined,k,tag,F,c,hCombined,hCombinedHalt,hCombinedClock,OCombined,
    tq,u,tf,v,hHandoff,hHandoffHalt,hFactor,hFactorHalt,hTotal,hTq,hTf,hCombinedState,ORaw⟩:=
      NLARootLargeRecoveryHandoff.recoveryProgram_correct_with_runs
        m bits source arena queryArena (derivativeDegree m) (initial.indices 5) (initial.indices 33000)
        hm p hp hDegree (hSeparate.trans hArenaBefore) {outer with pc:=0} rfl
        hMeta hSuccess0 hCache hPrecision
  let chainTicks:=tr+1+(tq+1+0)
  have trace : ChainExecution (largeReturnSources 4) child chainTicks u :=
    ChainExecution.cons _ _ _ _ _ _ _ hReturn hReturnHalt
      (ChainExecution.cons _ _ _ _ _ _ _ hHandoff hHandoffHalt (ChainExecution.nil u))
  let queried : MachineState:={u with pc:=label 4 2 8}
  have hPlacedReturn : execute fixedProgram chainTicks child=some queried :=
    placed_chain_execute 4 2 7 8 chainTicks (largeReturnSources 4)
      (by simp [largeReturnSources]) (by rw [parts_length];decide) (by rfl)
      child u hChildPc trace
  let final : MachineState:={v with pc:=label 4 2 9}
  have hPlacedFactor : execute fixedProgram (tf+1) queried=some final :=
    placed_kernel_execute 4 2 8 9 tf NLABalancedRecoveryUniformClock.recoveryProgram
      (by rw [parts_length];decide) (by rfl) queried v rfl hFactor hFactorHalt
  have hFirst : execute fixedProgram (tc+chainTicks) initial=some queried := by
    rw [execute_add,hChild,Option.bind_some];exact hPlacedReturn
  have hAll : execute fixedProgram (tc+chainTicks+(tf+1)) initial=some final := by
    rw [execute_add,hFirst,Option.bind_some];exact hPlacedFactor
  have O : NLARootLargeRecoveryHandoff.Output m bits source arena queryArena
      (initial.indices 5) (initial.indices 33000) k tag p F c {outer with pc:=0} final := by
    simpa only [final] using ORaw.pc_transfer 0 (label 4 2 9)
  let overhead:=tp+1+tt+chainTicks+(tf+1)
  have hOverheadEq : overhead=tp+tt+tr+total+3 := by
    dsimp only [overhead,chainTicks]
    omega
  have hClock : (overhead:ℝ)≤largeOverheadBound m bits source arena
      (initial.indices 5) (initial.indices 33000) := by
    have hpR : (tp:ℝ)≤(preparationClock m bits:ℝ) := by exact_mod_cast hPreparationClock
    have htR : (tt:ℝ)≤6 := by exact_mod_cast hRouterClock
    have hrR : (tr:ℝ)≤((NLARootDerivativeReturnExecution.returnClock
        (savedWords m bits source arena (initial.indices 5) (initial.indices 33000) (precisionB m bits)
          (derivativeDegree m) (NLAHighDerivativeSetup.outputBase m arena)
          (NLAHighDerivativeSetup.workspaceEnd m arena)
          (childExponent m (derivativeDegree m) (dilation m) bits))+
        NLALargeAnnulusOuterExecution.outerClock 4 m (precisionB m bits) (derivativeDegree m)+2:ℕ):ℝ) := by
      exact_mod_cast hReturnClock
    rw [hOverheadEq]
    dsimp only [largeOverheadBound]
    simp only [Nat.cast_add,Nat.cast_ofNat] at hrR ⊢
    linarith only [hpR,htR,hrR,hCombinedClock]
  refine ⟨tc+chainTicks+(tf+1),overhead,ts,final,k,tag,F,c,queryArena,outer,hAll,rfl,?_,hTree,hClock,?_,O,hArenaBefore,?_,?_,?_⟩
  · dsimp only [overhead,tc,chainTicks]
    omega
  · dsimp only [queryArena]
    rw [hChildFront]
  · intro x hx
    exact (O.memory_prefix x (by omega)).trans (hMem x hx)
  · intro i hi;exact (O.index_frame i hi).trans (hIndex i hi)
  · intro i hi;exact (O.real_frame i hi).trans (hReal i hi)

end NLARootRecursiveCertifiedLargePath
end
