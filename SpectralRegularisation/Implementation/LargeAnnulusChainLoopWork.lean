module

public import SpectralRegularisation.Implementation.LargeAnnulusChainLoopFrameWork
public import SpectralRegularisation.Implementation.LargeAnnulusChainContinuationWork
public import SpectralRegularisation.Implementation.LargeAnnulusChainHistoryWork

@[expose] public section

/-! Finite ordinary-input execution of the actual chain loop. Induction
tracks the charged physical countdown, not a supplied semantic oracle.
Every produced history is constructed from the executed iteration results.
The separate prefix computes the initial countdown from the input degree. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusChainLoop
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALargeAnnulusChainCalls NLALargeAnnulusChainContinuation NLALargeAnnulusChainHistory
  NLAThreeShellCentreMachine
open scoped BigOperators

def Outcome (radix m B source arena : ℕ) (p : ℂ[X]) (k : ℕ) (c : ℂ)
    (final : MachineState) : Prop:=
  (∃ lastInput : MachineState,NLALargeAnnulusIteration.Success radix m B source arena p lastInput final) ∨
    (final.indices 3=0 ∧ final.indices 30030=0 ∧
      Produced m B p k c (outputCentre final) (final.registers 12))

theorem loop_correct (radix m B source arena : ℕ) (hRadix : 2≤radix) (hm : 200<m)
    (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖≤1) (hSeparate : source+2*(m+1)≤arena) :
    ∀ k,0<k → ∀ (initial : MachineState) (c : ℂ),‖c‖≤3 →
      Metadata m B source arena initial → initial.indices 30030=k →
      initial.pc=NLALargeAnnulusChainProgram.address radix 2 →
      initial.indices 0=m → initial.indices 15=source → initial.indices 17=arena →
      initial.indices 197=B → (⟨initial.registers 0,initial.registers 1⟩ : ℂ)=c →
      (∀ i<m+1,readComplex initial.memory source i=p.coeff i) →
      ∃ ticks final,execute (NLALargeAnnulusChainProgram.chainProgram radix) ticks initial=some final ∧
        ticks≤k*(3*NLALargeAnnulusQueryCall.queryClock radix m B+83) ∧
        Halted (NLALargeAnnulusChainProgram.chainProgram radix) final ∧
        final.pc=NLALargeAnnulusChainProgram.address radix 4 ∧
        NLALargeAnnulusChainLoopFrame.Frame radix m B source arena p initial final ∧
        Metadata m B source arena final ∧ Outcome radix m B source arena p k c final := by
  intro k
  induction k with
  | zero => intro hk;omega
  | succ k ih =>
    intro hk initial c hC hMeta hK hPc hM hSource hArena hB hCentre hWords
    have hZero : initial.indices 30024=0:=hMeta.2.2.2.2.1
    obtain ⟨q,middle,hQuery,hQueryClock,hQueryFrame,hForce,hContract,hQueryOut⟩:=
      iteration_call radix m B source arena hRadix hm p c hMonic hDegree hUnit hC
        hSeparate initial hPc hM hSource hArena hB hZero hCentre hWords
    have hLoopFrame:=NLALargeAnnulusChainLoopFrame.frame_of_iteration hQueryFrame
    have hMetaMiddle:=NLALargeAnnulusChainCalls.metadata_transfer hQueryFrame hMeta
    have hMiddleK : middle.indices 30030=k+1:=
      (hQueryFrame.2.2.1 30030 (by omega)).trans hK
    rcases hQueryOut with ⟨hSuccess,hSuccessPc⟩|⟨hDisk,hDiskPc⟩
    · have hBudget : q≤(k+1)*(3*NLALargeAnnulusQueryCall.queryClock radix m B+83) := by
        rw [Nat.add_mul,one_mul]
        omega
      exact ⟨q,middle,hQuery,hBudget,
        NLALargeAnnulusChainProgram.program_halted radix middle hSuccessPc,hSuccessPc,
        hLoopFrame,hMetaMiddle,Or.inl ⟨initial,hSuccess⟩⟩
    · obtain ⟨r,hRadius,hData⟩:=disk_data_of_actual hDisk hForce hContract
      obtain ⟨t,ready,hContinuation,hContinuationClock,hReadyK,hMemory,hReals,hIndices,hContinueOut⟩:=
        continuation_call radix middle hDiskPc hMetaMiddle.2.2.2.2.1
          hMetaMiddle.2.2.2.2.2 (by omega)
      have hPrefix : execute (NLALargeAnnulusChainProgram.chainProgram radix) (q+t) initial=some ready := by
        rw [execute_add,hQuery,Option.bind_some]
        exact hContinuation
      have hReadyFrame:=NLALargeAnnulusChainLoopFrame.frame_after_continuation
        hLoopFrame hMemory hReals hIndices
      have hMetaReady:=NLALargeAnnulusChainLoopFrame.metadata_transfer hReadyFrame hMeta
      have hReadyCount : ready.indices 30030=k := by omega
      by_cases hkZero : k=0
      · have hReadyZero : ready.indices 30030=0:=hReadyCount.trans hkZero
        have hFinish : ready.pc=NLALargeAnnulusChainProgram.address radix 4 ∧
            ready.registers=middle.registers := by
          rcases hContinueOut with hDone|hNext
          · exact ⟨hDone.2.1,hDone.2.2⟩
          · have hp:=hNext.1
            omega
        have hTag : ready.indices 3=0:=(hIndices 3 (by decide)).trans hDisk.1
        have hY : outputCentre ready=outputCentre middle := by
          unfold outputCentre
          rw [hFinish.2]
        have hR : ready.registers 12=middle.registers 12:=congrFun hFinish.2 12
        have hHistory : Produced m B p 1 c (outputCentre ready) (ready.registers 12) := by
          rw [hY,hR]
          exact produced_single hRadius hData
        have hBudget : q+t≤(k+1)*(3*NLALargeAnnulusQueryCall.queryClock radix m B+83) := by
          rw [hkZero,zero_add,one_mul]
          omega
        exact ⟨q+t,ready,hPrefix,hBudget,
          NLALargeAnnulusChainProgram.program_halted radix ready hFinish.1,hFinish.1,
          hReadyFrame,hMetaReady,Or.inr ⟨hTag,hReadyZero,by simpa only [hkZero,zero_add] using hHistory⟩⟩
      · have hkPos : 0<k:=Nat.pos_of_ne_zero hkZero
        have hNext : 0<ready.indices 30030 ∧
            ready.pc=NLALargeAnnulusChainProgram.address radix 2 ∧
            ready.indices 0=middle.indices 30000 ∧ ready.indices 15=middle.indices 30001 ∧
            ready.indices 17=middle.indices 30002 ∧ ready.indices 197=middle.indices 30003 ∧
            (⟨ready.registers 0,ready.registers 1⟩ : ℂ)=outputCentre middle := by
          rcases hContinueOut with hDone|hNext
          · have hz:=hDone.1
            omega
          · exact hNext
        obtain ⟨u,final,hRec,hRecClock,hHalt,hEnd,hRecFrame,hMetaFinal,hRecOut⟩:=
          ih hkPos ready (outputCentre middle) hData.2.2.1 hMetaReady hReadyCount hNext.2.1
            (hNext.2.2.1.trans hMetaMiddle.1)
            (hNext.2.2.2.1.trans hMetaMiddle.2.1)
            (hNext.2.2.2.2.1.trans hMetaMiddle.2.2.1)
            (hNext.2.2.2.2.2.1.trans hMetaMiddle.2.2.2.1)
            hNext.2.2.2.2.2.2 hReadyFrame.1
        have hAll : execute (NLALargeAnnulusChainProgram.chainProgram radix) ((q+t)+u) initial=some final := by
          rw [execute_add,hPrefix,Option.bind_some]
          exact hRec
        refine ⟨(q+t)+u,final,hAll,?_,hHalt,hEnd,
          NLALargeAnnulusChainLoopFrame.frame_trans hReadyFrame hRecFrame,hMetaFinal,?_⟩
        · calc
            (q+t)+u≤(3*NLALargeAnnulusQueryCall.queryClock radix m B+83)+
                k*(3*NLALargeAnnulusQueryCall.queryClock radix m B+83) := by omega
            _=(k+1)*(3*NLALargeAnnulusQueryCall.queryClock radix m B+83) := by ring
        · rcases hRecOut with hSuccess|⟨hTag,hCount,hTail⟩
          · exact Or.inl hSuccess
          · exact Or.inr ⟨hTag,hCount,produced_cons hkPos hData hTail⟩

end NLALargeAnnulusChainLoop
end
