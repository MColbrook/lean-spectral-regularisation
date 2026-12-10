module

public import SpectralRegularisation.Implementation.PolynomialFullGcdEuclideanProgramWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdBoundsWork

@[expose] public section

/-! Actual Euclidean continuation from ordinary C/D coefficient words.
All quotient/remainder words are computed by the concrete division program.
The transform pointer is retained, not yet multiplied into a global transform. -/
noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialFullGcdEuclideanExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAPolynomialFullGcdEuclideanProgram
open NLAResultantScalarFactorMachine (word)
attribute [local irreducible] run

theorem continuationProgram_correct (k N cbase dbase frontier matrix t : ℕ) (hk : 2  ≤  k)
    (C D : Polynomial ℂ) (hD : D  ≠  0) (hc : C.degree < (N : WithBot ℕ))
    (hBeforeC : cbase+2*N  ≤  frontier)
    (hBeforeD : dbase+2*(D.natDegree+1)  ≤  frontier)
    (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 0=N) (hM : initial.indices 1=D.natDegree+1)
    (hCB : initial.indices 15=cbase) (hDB : initial.indices 16=dbase)
    (hEnd : initial.indices 17=frontier) (hMatrix : initial.indices 18=matrix)
    (hT : initial.indices 19=t)
    (hCWords : ∀ i<N,readComplex initial.memory cbase i=C.coeff i)
    (hDWords : ∀ i<D.natDegree+1,readComplex initial.memory dbase i=D.coeff i) :
    let M:=D.natDegree+1
    let L:=N-D.natDegree
    let P:=NLATruncatedReciprocalMachine.workCapacity M L
    let K:=Nat.clog 2 (max M L)
    let qbase:=frontier+4*M+2*N+2*P
    let rbase:=frontier+4*M
    let finish:=frontier+4*M+2*N+(10+67*k)*P
    ∃ ticks final,execute (continuationProgram k) ticks initial=some final ∧
      Halted (continuationProgram k) final ∧
      final.indices 0=M ∧ final.indices 1=N ∧
      final.indices 15=dbase ∧ final.indices 16=rbase ∧ final.indices 17=finish ∧
      final.indices 18=qbase ∧ final.indices 19=P ∧
      final.indices 20=matrix ∧ final.indices 21=t ∧
      final.indices 13000=N ∧ final.indices 13001=M ∧
      final.indices 13002=cbase ∧ final.indices 13003=dbase ∧
      M ≤ P ∧ L ≤ P ∧ 0<P ∧ P<2*max 1 (max M L) ∧
      (∀ i<M,readComplex final.memory dbase i=D.coeff i) ∧
      (∀ i<N,readComplex final.memory rbase i=(C%D).coeff i) ∧
      (∀ i<P,readComplex final.memory qbase i=(C/D).coeff i) ∧
      word final 32 33=word initial 32 33 ∧
      (∀ x,x<frontier ∨ finish ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,13020 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,34 ≤ i → i ≠ 40 → i ≠ 41 → final.registers i=initial.registers i) ∧
      ticks ≤ K*(2*NLAToomRootExecution.rootClock k P+48*P+102)+
        2*NLAToomRootExecution.rootClock k P+113*P+52*N+11*L+72*M+3*K+503 := by
  let ready:=run inputAssignments initial
  obtain ⟨zeroR,nR,mR,cR,dR,matR,tR,nD,mD,cD,dD,endD,arenaD⟩:=input_values initial
  have memR : ready.memory=initial.memory:=run_memory _ _
  obtain ⟨td,v,ed,hd,pcD,qD,pD,rD,nOut,endOut,mp,lp,pos,up,qWords,rWords,
    weightD,memD,ixD,regD,costD⟩:=
    NLAPolynomialEuclideanDivision.euclideanProgram_correct k N 0 cbase dbase frontier hk
      C D hD hc hBeforeC hBeforeD {ready with pc:=0} rfl
      (nD.trans hN) (mD.trans hM) arenaD (cD.trans hCB) (dD.trans hDB) (endD.trans hEnd)
      (by simpa only [zero_add,memR] using hCWords)
      (by simpa only [zero_add,memR] using hDWords)
  have keep (i : ℕ) (hi : 13000 ≤ i) : v.indices i=ready.indices i:=
    ixD i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have zeroV : v.indices 13010=0:=(keep _ (by decide)).trans zeroR
  let result:=run outputAssignments {v with pc:=0}
  obtain ⟨nO,mO,dO,rO,endO,qO,pO,matO,tO⟩:=output_values {v with pc:=0} zeroV
  obtain ⟨eo,ho,_⟩:=program_correct outputAssignments {v with pc:=0} rfl
  have inner:=sequence_execute (NLAPolynomialEuclideanDivision.euclideanProgram k)
    (program outputAssignments) td 9 {ready with pc:=0} v result ed hd eo ho
  obtain ⟨ei,hi,_⟩:=program_correct inputAssignments initial hpc
  have all:=sequence_execute (program inputAssignments)
    (sequence (NLAPolynomialEuclideanDivision.euclideanProgram k) (program outputAssignments))
    13 (td+1+9) initial ready
    (relocateState (NLAPolynomialEuclideanDivision.euclideanProgram k).length result) ei hi inner.1 inner.2
  refine ⟨13+1+(td+1+9),_,all.1,all.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,mp,lp,pos,up,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · exact nO.trans ((keep _ (by decide)).trans (mR.trans hM))
  · exact mO.trans ((keep _ (by decide)).trans (nR.trans hN))
  · exact dO.trans ((keep _ (by decide)).trans (dR.trans hDB))
  · change result.indices 16 = _
    simpa only [zero_add] using rO.trans rD
  · exact endO.trans endOut
  · change result.indices 18 = _
    simpa only [zero_add] using qO.trans qD
  · exact pO.trans pD
  · exact matO.trans ((keep _ (by decide)).trans (matR.trans hMatrix))
  · exact tO.trans ((keep _ (by decide)).trans (tR.trans hT))
  · exact (output_frame {v with pc:=0} 13000 (by decide)).trans
      ((keep _ (by decide)).trans (nR.trans hN))
  · exact (output_frame {v with pc:=0} 13001 (by decide)).trans
      ((keep _ (by decide)).trans (mR.trans hM))
  · exact (output_frame {v with pc:=0} 13002 (by decide)).trans
      ((keep _ (by decide)).trans (cR.trans hCB))
  · exact (output_frame {v with pc:=0} 13003 (by decide)).trans
      ((keep _ (by decide)).trans (dR.trans hDB))
  · intro i hi
    change readComplex result.memory dbase i=D.coeff i
    rw [show result.memory=v.memory from run_memory _ _]
    rw [readComplex,memD _ (Or.inl (by omega)),memD _ (Or.inl (by omega))]
    simpa only [memR,readComplex] using hDWords i hi
  · intro i hi
    change readComplex result.memory _ i=(C%D).coeff i
    rw [show result.memory=v.memory from run_memory _ _]
    simpa only [zero_add] using rWords i hi
  · intro i hi
    change readComplex result.memory _ i=(C/D).coeff i
    rw [show result.memory=v.memory from run_memory _ _]
    simpa only [zero_add] using qWords i hi
  · have realR : ready.registers = initial.registers := run_reals _ _
    simpa only [word,relocateState,result,run_reals,realR] using weightD
  · intro x hx
    change result.memory x=initial.memory x
    rw [show result.memory=v.memory from run_memory _ _,memD x (by simpa only [zero_add] using hx),memR]
  · intro i hi
    exact (output_frame {v with pc:=0} i (by omega)).trans
      ((keep i (by omega)).trans (input_frame initial i hi))
  · intro i hi h40 h41
    change result.registers i=initial.registers i
    rw [show result.registers=v.registers from run_reals _ _,regD i hi h40 h41]
    exact congrFun (run_reals inputAssignments initial) i

end NLAPolynomialFullGcdEuclideanExecution
end
