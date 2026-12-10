module

public import SpectralRegularisation.Implementation.VectorProjectionDotLoopWork
public import SpectralRegularisation.Implementation.VectorProjectionMeaningWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorProjectionRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAVectorProjectionProgram NLAVectorProjectionExecution NLAVectorProjectionMath
open NLAVectorProjectionDotData NLAVectorSquaredSumProgram NLAVectorSquaredSumData

structure Result (count u reference residual : ℕ) (initial final : MachineState) : Prop
    extends Inputs count u reference residual final where
  realPart : final.registers 90=(coefficient count u reference initial.memory).re
  imagPart : final.registers 91=(coefficient count u reference initial.memory).im
  norm : final.registers 92=value count 1 u initial.memory
  positive_norm : 0 < value count 1 u initial.memory → 0 < final.registers 92
  words : ∀ j < count,readComplex final.memory residual j =
    readComplex initial.memory residual j -
      coefficient count u reference initial.memory*readComplex initial.memory u j
  u_words : ∀ j < count,readComplex final.memory u j=readComplex initial.memory u j
  reference_words : ∀ j < count,readComplex final.memory reference j=readComplex initial.memory reference j
  memory : ∀ a,a<residual ∨ residual+2*count ≤ a → final.memory a=initial.memory a
  indices : ∀ k,90000 ≤ k → final.indices k=initial.indices k
  reals : ∀ k,200 ≤ k → final.registers k=initial.registers k

/-- Actual immutable-reference projection, including empty/zero-denominator cases.
GS callers must prove the source norm positive; no such positivity is needed for this total kernel. -/
theorem projectionProgram_correct (count u reference residual : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (h : Inputs count u reference residual initial)
    (hUF : u+2*count ≤ reference ∨ reference+2*count ≤ u)
    (hUV : u+2*count ≤ residual ∨ residual+2*count ≤ u)
    (hFV : reference+2*count ≤ residual ∨ residual+2*count ≤ reference) :
    ∃ ticks final,execute projectionProgram ticks initial=some final ∧
      Halted projectionProgram final ∧ final.pc=62 ∧ ticks ≤ 44*count+18 ∧
      Result count u reference residual initial final := by
  obtain ⟨d,ed,pd,hd⟩ := NLAVectorProjectionDotLoop.dot_stage count u reference residual initial hp h
  obtain ⟨tq,eq,hq⟩ := quotient_execution d pd hd.zeroReal (by
    rw [hd.norm]
    exact value_nonnegative count 1 u initial.memory)
  let q := quotientState d
  let a := axpySetupState q
  have ea : execute projectionProgram 3 q=some a :=
    axpySetup_execution q rfl hd.zeroNat
  have ha := NLAVectorProjectionAxpyData.setup_invariant count u reference residual initial d hd
  obtain ⟨final,ef,pf,hf⟩ := NLAVectorProjectionAxpyLoop.loop_remaining count 0 count u reference residual
    initial a ha (by omega) hUV
  have e0 := NLAScalarTrialSelector.execute_trans projectionProgram (22*count+10) tq initial d q ed eq
  have e1 := NLAScalarTrialSelector.execute_trans projectionProgram (22*count+10+tq) 3 initial q a e0 ea
  have e2 := NLAScalarTrialSelector.execute_trans projectionProgram (22*count+10+tq+3) (22*count+1)
    initial a final e1 ef
  refine ⟨22*count+10+tq+3+(22*count+1),final,e2,ending_halted final pf,pf,by omega,?_⟩
  refine ⟨⟨hf.count_eq,hf.u_eq,hf.reference_eq,hf.residual_eq⟩,hf.realPart,hf.imagPart,hf.norm,
    ?_,NLAVectorProjectionMeaning.words count u reference residual initial final hf,
    NLAVectorProjectionMeaning.source_words count u reference residual u initial final hf hUV,
    NLAVectorProjectionMeaning.source_words count u reference residual reference initial final hf hFV,
    NLAVectorProjectionMeaning.memory_frame count u reference residual initial final hf,?_,?_⟩
  · intro hx
    rw [hf.norm]
    exact hx
  · intro k hk
    exact hf.indices k (Or.inr (by omega))
  · intro k hk
    exact hf.reals k (Or.inr (by omega))

end NLAVectorProjectionRoot
end
