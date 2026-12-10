module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterArgumentsWork

@[expose] public section

/-! The charged matrix-join stage of the outer loop. Supplied arrays are
the actual earlier outputs retained below the monotone frontier. The global
canonical-prefix invariant separately proves the crop keeps the whole matrix. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterJoin
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAPolynomialFullGcdOuterProgram NLAPolynomialFullGcdOuterArguments
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAPolynomialHalfGcdAlgebra
open Polynomial

def mergeProgram (k : ℕ) : Program := sequence (program joinAssignments)
  (sequence (NLAPolynomialMatrixJoin.joinProgram k) (program joinCacheAssignments))

theorem two_twice (n : ℕ) : 2*(2*n)=4*n := by omega
theorem two_thrice (n : ℕ) : 2*(3*n)=6*n := by omega

theorem mergeProgram_correct (k : ℕ) (hk : 2 ≤ k) (S R : Transform ℂ)
    (initial : MachineState) (hpc : initial.pc=0) (hZero : initial.indices 15040=0)
    (hPositive : 0 < initial.indices 15000)
    (hCountS : initial.indices 15025 ≤ initial.indices 15000)
    (hCountR : initial.indices 15005 ≤ initial.indices 15000)
    (hDegreeS : ∀ r < 4,(NLAPolynomialMatrixJoin.entry S r).degree  <  (initial.indices 15025 : WithBot ℕ))
    (hDegreeR : ∀ r < 4,(NLAPolynomialMatrixJoin.entry R r).degree  <  (initial.indices 15005 : WithBot ℕ))
    (hBeforeS : initial.indices 15024+8*initial.indices 15025 ≤ initial.indices 15014)
    (hBeforeR : initial.indices 15004+8*initial.indices 15005 ≤ initial.indices 15014)
    (hWordsS : TransformWords initial.memory (initial.indices 15024) (initial.indices 15025) S)
    (hWordsR : TransformWords initial.memory (initial.indices 15004) (initial.indices 15005) R) :
    let P:=initial.indices 15000
    let front:=initial.indices 15014
    let stride:=(4+67*k)*P
    let target:=front+16*P+8*stride
    let finish:=front+24*P+8*stride
    ∃ ticks final,execute (mergeProgram k) ticks initial=some final ∧ Halted (mergeProgram k) final ∧
      final.indices 15004=target ∧ final.indices 15005=P ∧ final.indices 15014=finish ∧
      TransformWords final.memory target P (compose S R) ∧
      (∀ x, x < front ∨ finish ≤ x  →  final.memory x=initial.memory x) ∧
      (∀ i : ℕ, 15000  ≤  i  →  i ≠ 15004  →  i ≠ 15005  →  i ≠ 15014  →  final.indices i=initial.indices i) ∧
      (∀ i : ℕ, 32  ≤  i  →  final.registers i=initial.registers i) ∧
      ticks ≤ 8*NLAToomRootExecution.rootClock k P+228*P+88*(2*P-1)+673 := by
  let ready:=run joinAssignments initial
  have vals : ready.indices 1500=initial.indices 15000 ∧ ready.indices 1600=0 ∧
      ready.indices 1601=initial.indices 15014 ∧ ready.indices 1608=initial.indices 15024 ∧
      ready.indices 1609=initial.indices 15025 ∧ ready.indices 1522=initial.indices 15004 ∧
      ready.indices 1523=initial.indices 15005 := join_values initial hZero
  have idx (i : ℕ) (hi : 15000 ≤ i) : ready.indices i=initial.indices i := join_index_frame initial i hi
  have wordsS : ∀ r < 4,∀ i < ready.indices 1609,
      NLAPolynomialDegree.readComplex ready.memory
        (ready.indices 1600+ready.indices 1608+2*ready.indices 1609*r) i=
          (NLAPolynomialMatrixJoin.entry S r).coeff i := by
    intro r hr i hi
    have hi' : i < initial.indices 15025 := by simpa only [vals.2.2.2.2.1] using hi
    have hm : ready.memory=initial.memory:=run_memory _ _
    simp only [vals.2.1,vals.2.2.2.1,vals.2.2.2.2.1,Nat.zero_add,hm]
    interval_cases r
    · exact hWordsS.1 i hi'
    · simpa [NLAPolynomialMatrixJoin.entry] using hWordsS.2.1 i hi'
    · simpa [NLAPolynomialMatrixJoin.entry,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,two_twice] using hWordsS.2.2.1 i hi'
    · simpa [NLAPolynomialMatrixJoin.entry,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,two_thrice] using hWordsS.2.2.2 i hi'
  have wordsR : ∀ r < 4,∀ i < ready.indices 1523,
      NLAPolynomialDegree.readComplex ready.memory
        (ready.indices 1600+ready.indices 1522+2*ready.indices 1523*r) i=
          (NLAPolynomialMatrixJoin.entry R r).coeff i := by
    intro r hr i hi
    have hi' : i < initial.indices 15005 := by simpa only [vals.2.2.2.2.2.2] using hi
    have hm : ready.memory=initial.memory:=run_memory _ _
    simp only [vals.2.1,vals.2.2.2.2.2.1,vals.2.2.2.2.2.2,Nat.zero_add,hm]
    interval_cases r
    · exact hWordsR.1 i hi'
    · simpa [NLAPolynomialMatrixJoin.entry] using hWordsR.2.1 i hi'
    · simpa [NLAPolynomialMatrixJoin.entry,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,two_twice] using hWordsR.2.2.1 i hi'
    · simpa [NLAPolynomialMatrixJoin.entry,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,two_thrice] using hWordsR.2.2.2 i hi'
  obtain ⟨tj,v,ej,hj,pcJ,baseJ,countJ,zeroJ,endJ,wordsJ,memJ,ixJ,regJ,costJ⟩:=
    NLAPolynomialMatrixJoin.joinProgram_correct k hk S R {ready with pc:=0} rfl
      (by simpa only [vals.1] using hPositive)
      (by simpa only [vals.2.2.2.2.1,vals.1] using hCountS)
      (by simpa only [vals.2.2.2.2.2.2,vals.1] using hCountR)
      (by simpa only [vals.2.2.2.2.1] using hDegreeS)
      (by simpa only [vals.2.2.2.2.2.2] using hDegreeR)
      (by simpa only [vals.2.2.2.1,vals.2.2.2.2.1,vals.2.2.1] using hBeforeS)
      (by simpa only [vals.2.2.2.2.2.1,vals.2.2.2.2.2.2,vals.2.2.1] using hBeforeR)
      wordsS wordsR
  have vZero : v.indices 15040=0 := (ixJ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans ((idx _ (by decide)).trans hZero)
  let out:=run joinCacheAssignments {v with pc:=0}
  have output : out.indices 15004=v.indices 1608 ∧ out.indices 15005=v.indices 1609 ∧
      out.indices 15014=v.indices 1601 := join_cache_values {v with pc:=0} vZero
  obtain ⟨eo,ho,_⟩:=program_correct joinCacheAssignments {v with pc:=0} rfl
  have middle:=sequence_execute (NLAPolynomialMatrixJoin.joinProgram k) (program joinCacheAssignments)
    tj joinCacheAssignments.length {ready with pc:=0} v out ej hj eo ho
  obtain ⟨er,hr,_⟩:=program_correct joinAssignments initial hpc
  have all:=sequence_execute (program joinAssignments)
    (sequence (NLAPolynomialMatrixJoin.joinProgram k) (program joinCacheAssignments))
    joinAssignments.length (tj+1+joinCacheAssignments.length) initial ready _ er hr middle.1 middle.2
  dsimp only
  refine ⟨joinAssignments.length+1+(tj+1+joinCacheAssignments.length),_,all.1,all.2,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change out.indices 15004=_
    rw [output.1,baseJ]
    simp only [vals.1,vals.2.1,vals.2.2.1,Nat.zero_add,Nat.sub_zero]
  · change out.indices 15005=_
    rw [output.2.1,countJ,vals.1]
  · change out.indices 15014=_
    rw [output.2.2,endJ,vals.1,vals.2.2.1]
  · have h (r : ℕ) (hr : r < 4) (i : ℕ) (hi : i < initial.indices 15000) := wordsJ r hr i (by simpa only [vals.1] using hi)
    change TransformWords v.memory _ _ _
    refine ⟨?_,?_,?_,?_⟩ <;> intro i hi
    · simpa [vals.1,vals.2.1,vals.2.2.1,NLAPolynomialMatrixJoin.entry] using h 0 (by decide) i hi
    · simpa [vals.1,vals.2.1,vals.2.2.1,NLAPolynomialMatrixJoin.entry] using h 1 (by decide) i hi
    · simpa [vals.1,vals.2.1,vals.2.2.1,NLAPolynomialMatrixJoin.entry,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,two_twice] using h 2 (by decide) i hi
    · simpa [vals.1,vals.2.1,vals.2.2.1,NLAPolynomialMatrixJoin.entry,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,two_thrice] using h 3 (by decide) i hi
  · intro x hx
    change v.memory x=initial.memory x
    exact (memJ x (by simpa only [vals.1,vals.2.1,vals.2.2.1,Nat.zero_add] using hx)).trans
      (congrFun (run_memory joinAssignments initial) x)
  · intro i hi h4 h5 h14
    change out.indices i=initial.indices i
    have cache : out.indices i=v.indices i := by
      apply run_index_outside
      simp [joinCacheAssignments,destination,h4,h5,h14]
    exact cache.trans ((ixJ i (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)).trans (idx i hi))
  · intro i hi
    exact (congrFun (run_reals joinCacheAssignments {v with pc:=0}) i).trans
      ((regJ i hi).trans (congrFun (run_reals joinAssignments initial) i))
  · simp only [vals.1] at costJ
    simp only [joinAssignments,joinCacheAssignments,List.length_cons,List.length_nil]
    omega

end NLAPolynomialFullGcdOuterJoin
end
