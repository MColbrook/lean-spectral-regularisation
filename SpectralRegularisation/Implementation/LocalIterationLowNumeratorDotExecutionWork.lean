module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologArgumentsWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologGeometryWork

@[expose] public section

/-! Actual r-by-d times d-by1 projection numerator computation.
Its input dot products are not supplied: the ordinary matrix kernel
constructs each from actual current conjugated basis and gathered words. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorDotExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLAPolynomialDegree
open NLALocalIterationLowNumeratorPrologProgram NLALocalIterationLowNumeratorCore
open NLALocalIterationLowNumeratorPrologSSA NLALocalIterationLowNumeratorPrologArguments
open NLALocalIterationLowNumeratorLayout NLALocalIterationLowNumeratorPrologGeometry

def dotClock (d r : ℕ) : ℕ := NLAGeneralRectangularProductProgram.clock r 1 d+8

structure Result (original : MachineState) (j q : ℕ) (initial final : MachineState) : Prop extends Core original j q final where
  words : ∀ k : Fin (original.indices 1),
    readComplex final.memory (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)) k.val=
      NLAGeneralRectangularProductWords.entryValue initial.memory 1 (original.indices 0)
        (basisStar (original.indices 0) (original.indices 1) (original.indices 31))
        (NLALocalIterationLowNumeratorLayout.input (original.indices 0) (original.indices 1) (original.indices 31)) k.val 0
  memory : ∀ a,a < NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31) ∨
    NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)+2*original.indices 1 <= a →
      final.memory a=initial.memory a
  indices : ∀ i,Outside i → final.indices i=initial.indices i
  registers : ∀ i,83 <= i → final.registers i=initial.registers i

theorem dotChain_correct (original : MachineState) (j q : ℕ) (initial : MachineState)
    (h : Core original j q initial) :
    ∃ ticks final,ChainExecution [program dotAssignments,NLAGeneralRectangularProductProgram.matrixProgram]
      initial ticks final ∧ ticks <= dotClock (original.indices 0) (original.indices 1) ∧
      Result original j q initial final := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let U:=basisStar d r F
  let X:=NLALocalIterationLowNumeratorLayout.input d r F
  let P:=NLALocalIterationLowNumeratorLayout.projection d r F
  let a:=run dotAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct dotAssignments {initial with pc:=0} rfl
  obtain ⟨ha,hm,hk,hn,hK,hL,hB⟩:=dot_values (h.output_pc 0)
  obtain ⟨g,heG,hhG,_,_,_,_,_,_,hwG,hmG,hiG,hrG⟩:=
    NLAGeneralRectangularProductRoot.matrixProgram_correct r 1 d U X P {a with pc:=0}
      rfl hm hk hn hK hL hB (dot_gaps d r F).1 (dot_gaps d r F).2
  have hg : Core original j q g:=ha.transfer (fun i hi=>hiG i (by have h:=protected_high i hi;omega))
  have hmA : a.memory=initial.memory:=run_memory dotAssignments {initial with pc:=0}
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
        (setup_outside dotAssignments (by simp [setups]) {initial with pc:=0} i hi)
    · intro i hi
      exact (hrG i (by omega)).trans (congrFun (run_reals dotAssignments {initial with pc:=0}) i)
  let ticks:=6+1+(NLAGeneralRectangularProductProgram.clock r 1 d+1+0)
  have hTrace : ChainExecution [program dotAssignments,NLAGeneralRectangularProductProgram.matrixProgram] initial ticks g:=
    .cons _ _ initial a g 6 _ heA hhA
      (.cons _ [] a g g (NLAGeneralRectangularProductProgram.clock r 1 d) 0 heG hhG (.nil g))
  exact ⟨ticks,g,hTrace,by dsimp [ticks,dotClock,d,r];omega,hResult⟩

end NLALocalIterationLowNumeratorDotExecution
end
