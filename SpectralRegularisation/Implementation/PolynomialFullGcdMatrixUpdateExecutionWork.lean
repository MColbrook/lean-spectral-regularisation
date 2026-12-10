module

public import SpectralRegularisation.Implementation.PolynomialFullGcdMatrixUpdateProgramWork
public import SpectralRegularisation.Implementation.PolynomialTransformScalarWriterWork

@[expose] public section

/-! Actual E(q)T from ordinary quotient and transform tables. The crop
capacity is supplied; full-prefix support is justified by outer GCD algebra. -/
noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialFullGcdMatrixUpdateExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAPolynomialFullGcdMatrixUpdateProgram NLAPolynomialHalfGcdAlgebra
open NLAPolynomialTransformScalarWriter (TransformWords)
attribute [local irreducible] run

theorem updateProgram_correct (k P matrix t qbase nq frontier : ℕ) (hk : 2 ≤ k)
    (T : Transform ℂ) (q : Polynomial ℂ) (hP : 0 < P) (ht : t ≤ P)
    (hDegrees : T.a.degree < (t : WithBot ℕ) ∧ T.b.degree < (t : WithBot ℕ) ∧
      T.c.degree < (t : WithBot ℕ) ∧ T.d.degree < (t : WithBot ℕ))
    (hq : q.degree < (nq : WithBot ℕ))
    (hBeforeT : matrix+8*t ≤ frontier) (hBeforeQ : qbase+2*nq ≤ frontier)
    (initial : MachineState) (hpc : initial.pc=0) (hCap : initial.indices 14000=P)
    (hTB : initial.indices 20=matrix) (hT : initial.indices 21=t)
    (hQB : initial.indices 18=qbase) (hNQ : initial.indices 19=nq)
    (hEnd : initial.indices 17=frontier)
    (hTWords : TransformWords initial.memory matrix t T)
    (hQWords : ∀ i < nq,readComplex initial.memory qbase i=q.coeff i) :
    let W:=P+nq
    let target:=frontier+2+14*W+8*((4+67*k)*W)
    let finish:=target+8*P
    ∃ ticks final,execute (updateProgram k) ticks initial=some final ∧
      Halted (updateProgram k) final ∧
      final.indices 0=initial.indices 0 ∧ final.indices 1=initial.indices 1 ∧
      final.indices 15=initial.indices 15 ∧ final.indices 16=initial.indices 16 ∧
      final.indices 17=finish ∧ final.indices 18=target ∧ final.indices 19=P ∧
      TransformWords final.memory target P (compose (NLAPolynomialHalfGcdAlgebra.step q) T) ∧
      (∀ x,x < frontier ∨ finish ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,14020 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,32 ≤ i → final.registers i=initial.registers i) ∧
      ticks ≤ 8*NLAToomRootExecution.rootClock k W+151*W+88*(2*W-1)+76*P+665 := by
  let ready:=run inputAssignments initial
  obtain ⟨zeroR,nR,mR,cR,dR,pR,matR,tR,qR,nqR,endR,arenaR⟩:=input_values initial
  have pReady : ready.indices 1500=P:=pR.trans hCap
  have matReady : ready.indices 1608=matrix:=matR.trans hTB
  have tReady : ready.indices 1609=t:=tR.trans hT
  have qReady : ready.indices 1524=qbase:=qR.trans hQB
  have nqReady : ready.indices 1525=nq:=nqR.trans hNQ
  have endReady : ready.indices 1601=frontier:=endR.trans hEnd
  have arenaReady : ready.indices 1600=0:=arenaR
  have memReady : ready.memory=initial.memory:=run_memory _ _
  have dg : ∀ r < 5,(NLAPolynomialEuclideanMatrix.inputPolynomial T.a T.b T.c T.d q r).degree <
      (NLAPolynomialEuclideanMatrix.inputCount ready r : WithBot ℕ) := by
    intro r hr
    interval_cases r
    · simpa [NLAPolynomialEuclideanMatrix.inputPolynomial,NLAPolynomialEuclideanMatrix.inputCount,tReady] using hDegrees.1
    · simpa [NLAPolynomialEuclideanMatrix.inputPolynomial,NLAPolynomialEuclideanMatrix.inputCount,tReady] using hDegrees.2.1
    · simpa [NLAPolynomialEuclideanMatrix.inputPolynomial,NLAPolynomialEuclideanMatrix.inputCount,tReady] using hDegrees.2.2.1
    · simpa [NLAPolynomialEuclideanMatrix.inputPolynomial,NLAPolynomialEuclideanMatrix.inputCount,tReady] using hDegrees.2.2.2
    · simpa [NLAPolynomialEuclideanMatrix.inputPolynomial,NLAPolynomialEuclideanMatrix.inputCount,nqReady] using hq
  have bef : ∀ r < 5,NLAPolynomialEuclideanMatrix.inputSource ready r+
      2*NLAPolynomialEuclideanMatrix.inputCount ready r ≤ ready.indices 1600+ready.indices 1601 := by
    intro r hr
    interval_cases r <;> simp [NLAPolynomialEuclideanMatrix.inputSource,
      NLAPolynomialEuclideanMatrix.inputCount,arenaReady,matReady,tReady,qReady,nqReady,endReady] <;> omega
  have ws : ∀ r < 5,∀ i < NLAPolynomialEuclideanMatrix.inputCount ready r,
      readComplex ready.memory (NLAPolynomialEuclideanMatrix.inputSource ready r) i=
        (NLAPolynomialEuclideanMatrix.inputPolynomial T.a T.b T.c T.d q r).coeff i := by
    intro r hr i hi
    interval_cases r
    · simpa [NLAPolynomialEuclideanMatrix.inputSource,NLAPolynomialEuclideanMatrix.inputPolynomial,
        arenaReady,matReady,memReady] using hTWords.1 i (by simpa [NLAPolynomialEuclideanMatrix.inputCount,tReady] using hi)
    · simpa [NLAPolynomialEuclideanMatrix.inputSource,NLAPolynomialEuclideanMatrix.inputPolynomial,
        arenaReady,matReady,tReady,memReady] using hTWords.2.1 i (by simpa [NLAPolynomialEuclideanMatrix.inputCount,tReady] using hi)
    · simpa [NLAPolynomialEuclideanMatrix.inputSource,NLAPolynomialEuclideanMatrix.inputPolynomial,
        arenaReady,matReady,tReady,memReady] using hTWords.2.2.1 i (by simpa [NLAPolynomialEuclideanMatrix.inputCount,tReady] using hi)
    · simpa [NLAPolynomialEuclideanMatrix.inputSource,NLAPolynomialEuclideanMatrix.inputPolynomial,
        arenaReady,matReady,tReady,memReady] using hTWords.2.2.2 i (by simpa [NLAPolynomialEuclideanMatrix.inputCount,tReady] using hi)
    · simpa [NLAPolynomialEuclideanMatrix.inputSource,NLAPolynomialEuclideanMatrix.inputPolynomial,
        arenaReady,qReady,memReady] using hQWords i (by simpa [NLAPolynomialEuclideanMatrix.inputCount,nqReady] using hi)
  obtain ⟨tm,v,em,hm,pcM,rows,ptrM,countM,endM,memM,ixM,regM,costM⟩:=
    NLAPolynomialEuclideanMatrix.matrixProgram_correct k hk T.a T.b T.c T.d q {ready with pc:=0} rfl
      (by simpa only [pReady] using hP) (by simpa only [tReady,pReady] using ht) dg bef ws
  have keep (i : ℕ) (hi : 14000 ≤ i) : v.indices i=ready.indices i:=
    ixM i (by omega) (by omega) (by omega) (by omega) (by omega)
  have zeroV : v.indices 14010=0:=(keep _ (by decide)).trans zeroR
  let result:=run outputAssignments {v with pc:=0}
  obtain ⟨nO,mO,cO,dO,endO,matO,tO⟩:=output_values {v with pc:=0} zeroV
  obtain ⟨eo,ho,_⟩:=program_correct outputAssignments {v with pc:=0} rfl
  have inner:=sequence_execute (NLAPolynomialEuclideanMatrix.matrixProgram k) (program outputAssignments)
    tm 7 {ready with pc:=0} v result em hm eo ho
  obtain ⟨ei,hi,_⟩:=program_correct inputAssignments initial hpc
  have all:=sequence_execute (program inputAssignments)
    (sequence (NLAPolynomialEuclideanMatrix.matrixProgram k) (program outputAssignments))
    12 (tm+1+7) initial ready (relocateState (NLAPolynomialEuclideanMatrix.matrixProgram k).length result)
    ei hi inner.1 inner.2
  refine ⟨12+1+(tm+1+7),_,all.1,all.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact nO.trans ((keep _ (by decide)).trans nR)
  · exact mO.trans ((keep _ (by decide)).trans mR)
  · exact cO.trans ((keep _ (by decide)).trans cR)
  · exact dO.trans ((keep _ (by decide)).trans dR)
  · change result.indices 17 = _
    simpa only [arenaReady,endReady,pReady,nqReady,zero_add] using endO.trans endM
  · change result.indices 18 = _
    simpa only [arenaReady,endReady,pReady,nqReady,zero_add,Nat.sub_zero] using matO.trans ptrM
  · exact tO.trans (countM.trans pReady)
  · change TransformWords result.memory _ P (compose (NLAPolynomialHalfGcdAlgebra.step q) T)
    rw [show result.memory=v.memory from run_memory _ _]
    have row (r : ℕ) (hr : r < 4) (i : ℕ) (hi : i < P) := rows r hr i (by simpa only [pReady] using hi)
    simp only [arenaReady,endReady,pReady,nqReady,zero_add] at row
    refine ⟨?_,?_,?_,?_⟩ <;> intro i hi
    · simpa [NLAPolynomialEuclideanMatrix.outputPolynomial,compose,NLAPolynomialHalfGcdAlgebra.step,sub_eq_add_neg,neg_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using row 0 (by decide) i hi
    · simpa [NLAPolynomialEuclideanMatrix.outputPolynomial,compose,NLAPolynomialHalfGcdAlgebra.step,sub_eq_add_neg,neg_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using row 1 (by decide) i hi
    · simpa [NLAPolynomialEuclideanMatrix.outputPolynomial,compose,NLAPolynomialHalfGcdAlgebra.step,sub_eq_add_neg,neg_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using row 2 (by decide) i hi
    · simpa [NLAPolynomialEuclideanMatrix.outputPolynomial,compose,NLAPolynomialHalfGcdAlgebra.step,sub_eq_add_neg,neg_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using row 3 (by decide) i hi
  · intro x hx
    change result.memory x=initial.memory x
    rw [show result.memory=v.memory from run_memory _ _]
    have hxM : x < ready.indices 1600+ready.indices 1601 ∨
        ready.indices 1600+(ready.indices 1601+2+14*(ready.indices 1500+ready.indices 1525)+
        8*((4+67*k)*(ready.indices 1500+ready.indices 1525))+8*ready.indices 1500) ≤ x := by
      simpa only [arenaReady,endReady,pReady,nqReady,zero_add] using hx
    exact (memM x hxM).trans (congrFun memReady x)
  · intro i hi
    exact (output_frame {v with pc:=0} i (by omega)).trans
      ((keep i (by omega)).trans (input_frame initial i hi))
  · intro i hi
    change result.registers i=initial.registers i
    rw [show result.registers=v.registers from run_reals _ _,regM i hi]
    exact congrFun (run_reals inputAssignments initial) i
  · simp only [pReady,nqReady] at costM
    omega

end NLAPolynomialFullGcdMatrixUpdateExecution
end
