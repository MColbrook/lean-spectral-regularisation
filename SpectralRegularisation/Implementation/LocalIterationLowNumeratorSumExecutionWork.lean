module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologArgumentsWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologGeometryWork

@[expose] public section

/-! Actual d-by-r times r-by1 reconstruction of the orthogonal projection.
Both thin factors are current ordinary arrays; no reconstructed vector
or successful trace is a supplied input. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorSumExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLAPolynomialDegree
open NLALocalIterationLowNumeratorPrologProgram NLALocalIterationLowNumeratorCore
open NLALocalIterationLowNumeratorPrologSSA NLALocalIterationLowNumeratorPrologArguments
open NLALocalIterationLowNumeratorLayout NLALocalIterationLowNumeratorPrologGeometry

def sumClock (d r : ℕ) : ℕ := NLAGeneralRectangularProductProgram.clock d 1 r+8

structure Result (original : MachineState) (j q : ℕ) (initial final : MachineState) : Prop extends Core original j q final where
  words : ∀ k : Fin (original.indices 0),
    readComplex final.memory (NLALocalIterationLowNumeratorLayout.sumVector (original.indices 0) (original.indices 1) (original.indices 31)) k.val=
      NLAGeneralRectangularProductWords.entryValue initial.memory 1 (original.indices 1)
        (basisPlain (original.indices 0) (original.indices 1) (original.indices 31))
        (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)) k.val 0
  memory : ∀ a,a < NLALocalIterationLowNumeratorLayout.sumVector (original.indices 0) (original.indices 1) (original.indices 31) ∨
    NLALocalIterationLowNumeratorLayout.sumVector (original.indices 0) (original.indices 1) (original.indices 31)+2*original.indices 0 <= a →
      final.memory a=initial.memory a
  indices : ∀ i,Outside i → final.indices i=initial.indices i
  registers : ∀ i,83 <= i → final.registers i=initial.registers i

theorem sumChain_correct (original : MachineState) (j q : ℕ) (initial : MachineState)
    (h : Core original j q initial) :
    ∃ ticks final,ChainExecution [program sumAssignments,NLAGeneralRectangularProductProgram.matrixProgram]
      initial ticks final ∧ ticks <= sumClock (original.indices 0) (original.indices 1) ∧
      Result original j q initial final := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let U:=basisPlain d r F
  let X:=NLALocalIterationLowNumeratorLayout.projection d r F
  let P:=NLALocalIterationLowNumeratorLayout.sumVector d r F
  let a:=run sumAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct sumAssignments {initial with pc:=0} rfl
  obtain ⟨ha,hm,hk,hn,hK,hL,hB⟩:=sum_values (h.output_pc 0)
  obtain ⟨g,heG,hhG,_,_,_,_,_,_,hwG,hmG,hiG,hrG⟩:=
    NLAGeneralRectangularProductRoot.matrixProgram_correct d 1 r U X P {a with pc:=0}
      rfl hm hk hn hK hL hB (sum_gaps d r F).1 (sum_gaps d r F).2
  have hg : Core original j q g:=ha.transfer (fun i hi=>hiG i (by have h:=protected_high i hi;omega))
  have hmA : a.memory=initial.memory:=run_memory sumAssignments {initial with pc:=0}
  have hResult : Result original j q initial g := by
    refine ⟨hg,?_,?_,?_,?_⟩
    · intro k
      have w:=hwG k.val k.isLt 0 (by decide)
      rw [hmA] at w
      simpa only [Nat.mul_one,Nat.add_zero] using w
    · intro x hx
      exact (hmG x (by simpa only [Nat.mul_one] using hx)).trans (congrFun hmA x)
    · intro i hi
      exact (hiG i (by unfold Outside at hi;omega)).trans
        (setup_outside sumAssignments (by simp [setups]) {initial with pc:=0} i hi)
    · intro i hi
      exact (hrG i (by omega)).trans (congrFun (run_reals sumAssignments {initial with pc:=0}) i)
  let ticks:=6+1+(NLAGeneralRectangularProductProgram.clock d 1 r+1+0)
  have hTrace : ChainExecution [program sumAssignments,NLAGeneralRectangularProductProgram.matrixProgram] initial ticks g:=
    .cons _ _ initial a g 6 _ heA hhA
      (.cons _ [] a g g (NLAGeneralRectangularProductProgram.clock d 1 r) 0 heG hhG (.nil g))
  exact ⟨ticks,g,hTrace,by dsimp [ticks,sumClock,d,r];omega,hResult⟩

end NLALocalIterationLowNumeratorSumExecution
end
