module

public import SpectralRegularisation.Implementation.PolynomialFullGcdNonbaseProgramWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdNonbaseBoundsWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdNonbaseMemoryWork

@[expose] public section

/-! Actual nonbase continuation, with all quotient and leading words derived
from the supplied ordinary C/D and transform tables. The surrounding half-round
and global transform accumulation are composed separately. -/
noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialFullGcdNonbaseExecution
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAPolynomialHalfGcdAlgebra
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAPolynomialFullGcdNonbaseProgram NLAPolynomialFullGcdNonbaseBounds
open NLAPolynomialFullGcdNonbaseMemory
open NLAResultantScalarFactorMachine (word)

theorem nonbaseProgram_correct (k P cbase dbase matrix t frontier : ℕ) (hk : 2 ≤ k)
    (C D : Polynomial ℂ) (T : Transform ℂ) (hC : C ≠ 0) (hD : D ≠ 0)
    (hP : 0 < P) (ht : t ≤ P)
    (hDegrees : T.a.degree < (t : WithBot ℕ) ∧ T.b.degree < (t : WithBot ℕ) ∧
      T.c.degree < (t : WithBot ℕ) ∧ T.d.degree < (t : WithBot ℕ))
    (hBeforeC : cbase+2*(C.natDegree+1) ≤ frontier)
    (hBeforeD : dbase+2*(D.natDegree+1) ≤ frontier)
    (hBeforeT : matrix+8*t ≤ frontier)
    (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 0=C.natDegree+1) (hM : initial.indices 1=D.natDegree+1)
    (hCB : initial.indices 15=cbase) (hDB : initial.indices 16=dbase)
    (hFront : initial.indices 17=frontier) (hTB : initial.indices 18=matrix)
    (hT : initial.indices 19=t) (hCap : initial.indices 14000=P)
    (hCW : ∀ i < C.natDegree+1,readComplex initial.memory cbase i=C.coeff i)
    (hDW : ∀ i < D.natDegree+1,readComplex initial.memory dbase i=D.coeff i)
    (hTW : TransformWords initial.memory matrix t T) :
    let N:=C.natDegree+1
    let M:=D.natDegree+1
    let L:=N-D.natDegree
    let Q:=NLATruncatedReciprocalMachine.workCapacity M L
    let F:=frontier+4*M+2*N+(10+67*k)*Q
    let target:=F+2+14*(P+Q)+8*((4+67*k)*(P+Q))
    let finish:=target+8*P
    ∃ ticks final,execute (nonbaseProgram k) ticks initial=some final ∧ Halted (nonbaseProgram k) final ∧
      final.indices 0=M ∧ final.indices 1=N ∧ final.indices 15=dbase ∧
      final.indices 16=frontier+4*M ∧ final.indices 17=finish ∧
      final.indices 18=target ∧ final.indices 19=P ∧
      (∀ i < M,readComplex final.memory dbase i=D.coeff i) ∧
      (∀ i < N,readComplex final.memory (frontier+4*M) i=(C%D).coeff i) ∧
      TransformWords final.memory target P (compose (NLAPolynomialHalfGcdAlgebra.step (C/D)) T) ∧
      word final 64 65=word initial 64 65*
        (word initial 48 49*((-1)^(C.natDegree*D.natDegree)*D.leadingCoeff^C.natDegree/C.leadingCoeff^D.natDegree)) ∧
      (∀ x,x < frontier ∨ finish ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,14020 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      ticks ≤ nonbaseClock k P N M := by
  let N:=C.natDegree+1
  let M:=D.natDegree+1
  let L:=N-D.natDegree
  let Q:=NLATruncatedReciprocalMachine.workCapacity M L
  let F:=frontier+4*M+2*N+(10+67*k)*Q
  let qbase:=frontier+4*M+2*N+2*Q
  let rbase:=frontier+4*M
  have hcDegree : C.degree < (N : WithBot ℕ) := by
    rw [degree_eq_natDegree hC]
    exact_mod_cast Nat.lt_succ_self C.natDegree
  obtain ⟨td,v,ed,hd,nV,mV,dV,rV,endV,qV,nqV,tbV,tV,cN,cM,cB,dB,
    mq,lq,qPos,qUp,dWords,rWords,qWords,oldWeight,memV,ixV,regV,costV⟩:=
    NLAPolynomialFullGcdEuclideanExecution.continuationProgram_correct k N cbase dbase frontier matrix t
      hk C D hD hcDegree hBeforeC hBeforeD initial hpc hN hM hCB hDB hFront hTB hT hCW hDW
  have inputC (i : ℕ) (hi : i < C.natDegree+1) : readComplex v.memory cbase i=C.coeff i :=
    (readComplex_transfer_below initial.memory v.memory cbase N frontier hBeforeC
      (fun x hx => memV x (Or.inl hx)) i hi).trans (hCW i hi)
  obtain ⟨l,el,hl,leadingC,leadingD,memL,ixL,regL⟩:=
    NLAPolynomialFullGcdLeadingRead.leadingProgram_correct C D cbase dbase {v with pc:=0}
      rfl cN cM cB dB inputC dWords
  have lN : l.indices 13000=C.natDegree+1:=(ixL _ (Or.inl (by decide))).trans cN
  have lM : l.indices 13001=D.natDegree+1:=(ixL _ (Or.inl (by decide))).trans cM
  obtain ⟨tw,w,ew,hw,globalWeight,nW,mW,dW,rW,endW,qW,nqW,tbW,tW,memW,ixW,regW,costW⟩:=
    NLAPolynomialFullGcdWeightExecution.weightProgram_correct C.natDegree D.natDegree {l with pc:=0}
      rfl lN lM (by change word l 34 35 ≠ 0;rw [leadingC];exact leadingCoeff_ne_zero.mpr hC)
  have lowL (i : ℕ) (hi : i < 13010) : l.indices i=v.indices i:=ixL i (Or.inl hi)
  have capW : w.indices 14000=P :=
    (ixW _ (by decide)).trans ((ixL _ (Or.inr (by decide))).trans ((ixV _ (by decide)).trans hCap))
  have matW : w.indices 20=matrix:=tbW.trans ((lowL _ (by decide)).trans tbV)
  have countW : w.indices 21=t:=tW.trans ((lowL _ (by decide)).trans tV)
  have qpW : w.indices 18=qbase:=qW.trans ((lowL _ (by decide)).trans qV)
  have qcW : w.indices 19=Q:=nqW.trans ((lowL _ (by decide)).trans nqV)
  have frontW : w.indices 17=F:=endW.trans ((lowL _ (by decide)).trans endV)
  have memWV : w.memory=v.memory:=memW.trans memL
  have geometry:=division_spans k N M Q frontier
  have twV : TransformWords v.memory matrix t T:=
    transformWords_transfer_below initial.memory v.memory matrix t frontier T hBeforeT
      (fun x hx => memV x (Or.inl hx)) hTW
  have twW : TransformWords w.memory matrix t T:=by rw [memWV];exact twV
  have qwW : ∀ i < Q,readComplex w.memory qbase i=(C/D).coeff i:=by
    rw [memWV];exact qWords
  have qSupport : (C/D).degree < (Q : WithBot ℕ):=
    lt_of_lt_of_le (NLAPolynomialEuclideanDivision.euclidean_support N C D hD hcDegree).1
      (by exact_mod_cast lq)
  obtain ⟨tm,out,em,hm,nO,mO,dO,rO,endO,matO,tO,wordsO,memO,ixO,regO,costO⟩:=
    NLAPolynomialFullGcdMatrixUpdateExecution.updateProgram_correct k P matrix t qbase Q F hk
      T (C/D) hP ht hDegrees qSupport (hBeforeT.trans geometry.1) geometry.2.1
      {w with pc:=0} rfl capW matW countW qpW qcW frontW twW qwW
  have last:=sequence_execute NLAPolynomialFullGcdWeightProgram.weightProgram
    (NLAPolynomialFullGcdMatrixUpdateProgram.updateProgram k) tw tm {l with pc:=0} w out ew hw em hm
  have leadingTrace:=sequence_execute NLAPolynomialFullGcdLeadingRead.leadingProgram
    (sequence NLAPolynomialFullGcdWeightProgram.weightProgram (NLAPolynomialFullGcdMatrixUpdateProgram.updateProgram k))
    16 (tw+1+tm) {v with pc:=0} l (relocateState NLAPolynomialFullGcdWeightProgram.weightProgram.length out)
    el hl last.1 last.2
  have all:=sequence_execute (NLAPolynomialFullGcdEuclideanProgram.continuationProgram k)
    (sequence NLAPolynomialFullGcdLeadingRead.leadingProgram
      (sequence NLAPolynomialFullGcdWeightProgram.weightProgram (NLAPolynomialFullGcdMatrixUpdateProgram.updateProgram k)))
    td (16+1+(tw+1+tm)) initial v
    (relocateState NLAPolynomialFullGcdLeadingRead.leadingProgram.length
      (relocateState NLAPolynomialFullGcdWeightProgram.weightProgram.length out)) ed hd leadingTrace.1 leadingTrace.2
  have liveReal (i : ℕ) (hi : 48 ≤ i) : l.registers i=initial.registers i:=
    (regL i (by omega)).trans (regV i (by omega) (by omega) (by omega))
  have globalL : word l 64 65=word initial 64 65 := by
    apply Complex.ext
    · exact liveReal _ (by decide)
    · exact liveReal _ (by decide)
  have localL : word l 48 49=word initial 48 49 := by
    apply Complex.ext
    · exact liveReal _ (by decide)
    · exact liveReal _ (by decide)
  have globalO : word out 64 65=word w 64 65 := by
    apply Complex.ext
    · exact regO _ (by decide)
    · exact regO _ (by decide)
  refine ⟨td+1+(16+1+(tw+1+tm)),_,all.1,all.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,wordsO,?_,?_,?_,?_,?_⟩
  · exact nO.trans (nW.trans ((lowL _ (by decide)).trans nV))
  · exact mO.trans (mW.trans ((lowL _ (by decide)).trans mV))
  · exact dO.trans (dW.trans ((lowL _ (by decide)).trans dV))
  · exact rO.trans (rW.trans ((lowL _ (by decide)).trans rV))
  · exact endO
  · exact matO
  · exact tO
  · intro i hi
    change readComplex out.memory dbase i=D.coeff i
    exact (readComplex_transfer_below w.memory out.memory dbase M F (hBeforeD.trans geometry.1)
      (fun x hx => memO x (Or.inl hx)) i hi).trans (by rw [memWV];exact dWords i hi)
  · intro i hi
    change readComplex out.memory rbase i=(C%D).coeff i
    exact (readComplex_transfer_below w.memory out.memory rbase N F geometry.2.2
      (fun x hx => memO x (Or.inl hx)) i hi).trans (by rw [memWV];exact rWords i hi)
  · change word out 64 65= _
    rw [globalO]
    change word w 64 65=word l 64 65*(word l 48 49*
      ((-1)^(C.natDegree*D.natDegree)*word l 38 39^C.natDegree/word l 34 35^D.natDegree)) at globalWeight
    simpa only [globalL,localL,leadingC,leadingD] using globalWeight
  · intro x hx
    change out.memory x=initial.memory x
    have hxO : x < F ∨ F+2+14*(P+Q)+8*((4+67*k)*(P+Q))+8*P ≤ x := by
      rcases hx with hx|hx
      · left;exact lt_of_lt_of_le hx geometry.1
      · right;exact hx
    have hxV : x < frontier ∨ F ≤ x := by
      rcases hx with hx|hx
      · left;exact hx
      · right
        exact (show F ≤ F+2+14*(P+Q)+8*((4+67*k)*(P+Q))+8*P by omega).trans hx
    exact (memO x hxO).trans ((congrFun memWV x).trans (memV x hxV))
  · intro i hi
    exact (ixO i hi).trans ((ixW i (by omega)).trans
      ((ixL i (Or.inr (by omega))).trans (ixV i (by omega))))
  · intro i hi
    exact (regO i (by omega)).trans ((regW i hi).trans
      ((regL i (by omega)).trans (regV i (by omega) (by omega) (by omega))))
  · dsimp only [nonbaseClock,N,M,L,Q] at costV costW costO ⊢
    simp only [Nat.add_sub_cancel] at costV costW costO ⊢
    omega

end NLAPolynomialFullGcdNonbaseExecution
end
