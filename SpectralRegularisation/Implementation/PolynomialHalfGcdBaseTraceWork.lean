module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdBaseWork

@[expose] public section

/-! The two base branches of the same recursive controller, including actual
scalar payload publication. The segment stops at the common child-completed
point before its parent-return/root-halt test is executed. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdBaseTrace
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdBase
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

attribute [local irreducible] rootProgram leafProgram address blockLengths

theorem leaf_call_block (k : ℕ) (constant : Bool) :
    block k (if constant then 3 else 2) = call k (if constant then 3 else 2) 21 (leafProgram constant) := by
  cases constant <;> rfl

theorem leaf_to_completed (k : ℕ) (constant : Bool) (initial : MachineState)
    (hpc : initial.pc = address k (if constant then 3 else 2))
    (hBeta : constant = true → word initial 38 39 ≠ 0) :
    let out := initial.indices 1600+initial.indices 1601
    ∃ ticks final, execute (rootProgram k) ticks initial = some final ∧ final.pc = address k 5 ∧
      (rootProgram k)[final.pc]? = some (.indexLiteral 1550 0 (address k 5+1)) ∧
      final.indices 1608 = initial.indices 1601 ∧ final.indices 1609 = 1 ∧
      final.indices 1601 = initial.indices 1601+8 ∧
      final.indices 1620 = (if constant then 0 else initial.indices 1510) ∧
      final.indices 1621 = (if constant then 1 else 0) ∧
      word final 48 49 = word initial 32 33 ∧
      word final 50 51 = (if constant then word initial 38 39 else word initial 34 35) ∧
      word final 52 53 = (if constant then -1 else 1) ∧
      TransformWords final.memory out 1 (leafTransform constant initial) ∧
      (∀ x, x < out ∨ out+8 ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → i ≠ 1511 → i ≠ 1516 → i ≠ 1550 → i ≠ 1551 → i ≠ 1552 →
        i ≠ 1601 → i ≠ 1608 → i ≠ 1609 → i ≠ 1620 → i ≠ 1621 → final.indices i = initial.indices i) ∧
      (∀ i, 54 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ (if constant then 197 else 52) := by
  dsimp only
  let b := if constant then 3 else 2
  obtain ⟨tl,vl,el,sl,pcL,matrixL,countL,frontL,degreeL,parityL,weightL,leadingL,wordsL,memL,metaL,regL,costL⟩ :=
    leafProgram_correct constant {initial with pc := 0} rfl hBeta
  let ready := callResult k b 21 vl
  have first := execute_call k b 21 (leafProgram constant) (by cases constant <;> decide)
    (leaf_call_block k constant) initial vl hpc tl el sl
  have readyPc : ready.pc = address k 21 := rfl
  have parityBound : ready.indices 1516 ≤ 1 := by
    change vl.indices 1516 ≤ 1
    rw [parityL]
    cases constant <;> decide
  obtain ⟨vp,ep,sp,pcP,degreeP,parityP,weightP,leadingP,detP,memP,metaP,regP⟩ :=
    NLAPolynomialHalfGcdPayload.publishProgram_correct {ready with pc := 0} rfl parityBound
  have second := execute_call k 21 5 NLAPolynomialHalfGcdPayload.publishProgram (by decide) rfl
    ready vp readyPc 10 ep sp
  let final := callResult k 21 5 vp
  have trace := NLAScalarTrialSelector.execute_trans (rootProgram k) (tl+1) 11 initial ready final first second
  have fetch := block_instruction k 5 0 (by decide) (by simp [block])
  have f : (rootProgram k)[final.pc]? = some (.indexLiteral 1550 0 (address k 5+1)) := by
    simpa only [final,callResult,Nat.add_zero,block,List.getElem?_cons_zero] using fetch
  have preserveIndex (i : ℕ) (h50 : i ≠ 1550) (h20 : i ≠ 1620) (h21 : i ≠ 1621) :
      final.indices i = vl.indices i := metaP i h50 h20 h21
  refine ⟨tl+1+11,final,trace,rfl,f,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (preserveIndex 1608 (by decide) (by decide) (by decide)).trans matrixL
  · exact (preserveIndex 1609 (by decide) (by decide) (by decide)).trans countL
  · exact (preserveIndex 1601 (by decide) (by decide) (by decide)).trans frontL
  · exact degreeP.trans degreeL
  · exact parityP.trans parityL
  · exact weightP.trans weightL
  · exact leadingP.trans leadingL
  · change word vp 52 53 = _
    rw [detP]
    change (-1:ℂ)^(vl.indices 1516) = _
    rw [parityL]
    cases constant <;> simp
  · change TransformWords vp.memory _ 1 _
    rw [memP]
    exact wordsL
  · intro x hx
    change vp.memory x = initial.memory x
    rw [memP]
    exact memL x hx
  · intro i hi h11 h16 h50 h51 h52 h1 h8 h9 h20 h21
    exact (preserveIndex i h50 h20 h21).trans (metaL i hi h11 h16 h50 h51 h52 h1 h8 h9)
  · intro i hi
    exact (regP i (Or.inr hi)).trans (regL i (by omega))
  · cases constant <;> simp_all only [Bool.false_eq_true,ite_false,ite_true] <;> omega

end NLAPolynomialHalfGcdBaseTrace
end
