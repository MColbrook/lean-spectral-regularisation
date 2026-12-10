module

public import SpectralRegularisation.Implementation.LargeAnnulusChainInitializationWork
public import SpectralRegularisation.Implementation.LargeAnnulusChainLoopWork

@[expose] public section

/-! Complete ordinary-input finite chain. The fixed program computes its
own depth and executes its loop. Its finite history is an output certificate,
never an input trace. Median/filter repetition and factor recovery follow
as separate clients of this executed endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusChainExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALargeAnnulusChainInitialization NLALargeAnnulusChainLoop
open scoped BigOperators

def indexScratch : List ℕ:=[100,102,103,104,105,30000,30001,30002,30003,
  30020,30021,30022,30023,30024,30025,30030]

def chainClock (radix m B : ℕ) : ℕ:=
  (3*Nat.clog 2 (100*(m+3))+19)+
    (2+Nat.clog 2 (100*(m+3)))*(3*NLALargeAnnulusQueryCall.queryClock radix m B+83)

def Frame (radix m B source arena : ℕ) (p : ℂ[X]) (initial final : MachineState) : Prop:=
  (∀ i < m+1,readComplex final.memory source i=p.coeff i) ∧
    (∀ x,x < arena ∨ NLAReadOnlyRadiiSetup.workspaceEnd radix m B arena ≤ x →
      final.memory x=initial.memory x) ∧
    (∀ i,4805 ≤ i → i∉indexScratch → final.indices i=initial.indices i) ∧
    (∀ i,4800 ≤ i → final.registers i=initial.registers i)

theorem chainProgram_correct (radix m B source arena : ℕ) (hRadix : 2≤radix) (hm : 200<m)
    (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖≤1) (hC : ‖c‖≤3)
    (hSeparate : source+2*(m+1)≤arena) (initial : MachineState) (hpc : initial.pc=0)
    (hM : initial.indices 0=m) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hCentre : (⟨initial.registers 0,initial.registers 1⟩ : ℂ)=c)
    (hWords : ∀ i < m+1,readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final,execute (NLALargeAnnulusChainProgram.chainProgram radix) ticks initial=some final ∧
      ticks≤chainClock radix m B ∧ Halted (NLALargeAnnulusChainProgram.chainProgram radix) final ∧
      final.pc=NLALargeAnnulusChainProgram.address radix 4 ∧
      Frame radix m B source arena p initial final ∧
      NLALargeAnnulusChainCalls.Metadata m B source arena final ∧
      Outcome radix m B source arena p (2+Nat.clog 2 (100*(m+3))) c final := by
  obtain ⟨ready,hPrefix,hReadyPc,hCount,hMeta,hReadyM,hReadyS,hReadyA,hReadyB,
    hMemory,hReals,hIndices⟩:=initial_prefix radix m B source arena initial hpc hM hSource hArena hB
  have hReadyCentre : (⟨ready.registers 0,ready.registers 1⟩ : ℂ)=c := by
    rw [hReals]
    exact hCentre
  have hReadyWords : ∀ i < m+1,readComplex ready.memory source i=p.coeff i := by
    rw [hMemory]
    exact hWords
  obtain ⟨ticks,final,hLoop,hClock,hHalt,hEnd,hFrame,hMetaFinal,hOutcome⟩:=
    loop_correct radix m B source arena hRadix hm p hMonic hDegree hUnit hSeparate
      (2+Nat.clog 2 (100*(m+3))) (by omega) ready c hC hMeta hCount hReadyPc
      hReadyM hReadyS hReadyA hReadyB hReadyCentre hReadyWords
  have hAll : execute (NLALargeAnnulusChainProgram.chainProgram radix)
      ((3*Nat.clog 2 (100*(m+3))+19)+ticks) initial=some final := by
    rw [execute_add,hPrefix,Option.bind_some]
    exact hLoop
  refine ⟨(3*Nat.clog 2 (100*(m+3))+19)+ticks,final,hAll,?_,hHalt,hEnd,?_,hMetaFinal,hOutcome⟩
  · exact Nat.add_le_add_left hClock _
  · refine ⟨hFrame.1,?_,?_,?_⟩
    · intro x hx
      exact (hFrame.2.1 x hx).trans (congrFun hMemory x)
    · intro i hi hNot
      have hNe : i≠30030 := by
        intro hEq
        apply hNot
        subst i
        decide
      exact (hFrame.2.2.1 i hi hNe).trans (hIndices i hNot)
    · intro i hi
      exact (hFrame.2.2.2 i hi).trans (congrFun hReals i)

end NLALargeAnnulusChainExecution
end
