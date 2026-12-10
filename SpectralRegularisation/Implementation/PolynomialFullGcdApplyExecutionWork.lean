module

public import SpectralRegularisation.Implementation.PolynomialFullGcdApplyPrefixWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdApplyTailWork

@[expose] public section

/-! Whole fixed outer-round application plus degree discovery. The matrix
is ordinary input here; its HGCD origin is discharged in the next client. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialFullGcdApplyExecution
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAPolynomialHalfGcdAlgebra
open NLAPolynomialFirstReturn (sequence_execute)
open NLAPolynomialFullGcdApplyProgram NLAPolynomialFullGcdApplyPrefix NLAPolynomialFullGcdApplyTail
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

theorem applyProgram_correct (radix P m t matrix sourceF sourceG frontier : ℕ)
    (hk : 2 ≤ radix) (hP : 0 < P) (hm : m ≤ P) (ht : t ≤ P)
    (T : Transform ℂ) (f g : Polynomial ℂ)
    (ha : T.a.degree < (t : WithBot ℕ)) (hb : T.b.degree < (t : WithBot ℕ))
    (hc : T.c.degree < (t : WithBot ℕ)) (hd : T.d.degree < (t : WithBot ℕ))
    (hf : f.degree < (P : WithBot ℕ)) (hg : g.degree < (m : WithBot ℕ))
    (hC : (act T f g).1 ≠ 0) (hOrder : (act T f g).2.natDegree ≤ (act T f g).1.natDegree)
    (hCDegree : (act T f g).1.degree < ((2*P-1:ℕ):WithBot ℕ))
    (hDDegree : (act T f g).2.degree < ((2*P-1:ℕ):WithBot ℕ))
    (hMatrix : matrix+8*t ≤ frontier) (hF : sourceF+2*P ≤ frontier) (hG : sourceG+2*m ≤ frontier)
    (initial : MachineState) (hpc : initial.pc = 0)
    (h0 : initial.indices 0 = t) (h15 : initial.indices 15 = matrix)
    (h17 : initial.indices 17 = frontier) (h18 : initial.indices 18 = P) (h19 : initial.indices 19 = m)
    (hFS : initial.indices 12000 = sourceF) (hGS : initial.indices 12001 = sourceG)
    (hTWords : TransformWords initial.memory matrix t T)
    (hFWords : ∀ i < P,readComplex initial.memory sourceF i = f.coeff i)
    (hGWords : ∀ i < m,readComplex initial.memory sourceG i = g.coeff i) :
    let stride := (4+67*radix)*P
    let C := (act T f g).1
    let D := (act T f g).2
    ∃ ticks final,execute (applyProgram radix) ticks initial = some final ∧ Halted (applyProgram radix) final ∧
      final.indices 0 = C.natDegree+1 ∧ final.indices 1 = (if D = 0 then 0 else D.natDegree+1) ∧
      final.indices 0 ≤ 2*P-1 ∧ final.indices 1 ≤ 2*P-1 ∧ final.indices 1 ≤ final.indices 0 ∧
      final.indices 15 = frontier+12*P ∧ final.indices 16 = frontier+12*P+2*stride ∧
      final.indices 17 = frontier+12*P+4*stride ∧ final.indices 18 = matrix ∧ final.indices 19 = t ∧
      (∀ i < 2*P-1,readComplex final.memory (final.indices 15) i = C.coeff i) ∧
      (∀ i < 2*P-1,readComplex final.memory (final.indices 16) i = D.coeff i) ∧
      word final 34 35 = C.leadingCoeff ∧ word final 38 39 = D.leadingCoeff ∧
      (∀ x,x < frontier ∨ frontier+12*P+4*stride ≤ x → final.memory x = initial.memory x) ∧
      (∀ i,12020 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i,40 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 4*NLAToomRootExecution.rootClock radix P+250*P+439 := by
  dsimp only
  obtain ⟨tp,v,ep,hp,cV,dV,kV,endV,_,matV,tV,_,_,wordsC,wordsD,memV,ixV,regV,costV⟩ :=
    prefixProgram_correct radix P m t matrix sourceF sourceG frontier hk hP hm ht T f g ha hb hc hd hf hg
      hMatrix hF hG initial hpc h0 h15 h17 h18 h19 hFS hGS hTWords hFWords hGWords
  obtain ⟨ts,w,es,hs,nF,mF,nBound,mBound,order,cF,dF,endF,matF,tF,leadF,leadG,memW,ixW,regW,costW⟩ :=
    tailProgram_correct (2*P-1) (frontier+12*P) (frontier+12*P+2*((4+67*radix)*P))
      (frontier+12*P+4*((4+67*radix)*P)) matrix t (act T f g).1 (act T f g).2
      hCDegree hDDegree hC hOrder {v with pc := 0} rfl kV cV dV endV matV tV wordsC wordsD
  have whole := sequence_execute (prefixProgram radix) tailProgram tp ts initial v w ep hp es hs
  refine ⟨tp+1+ts,relocateState (prefixProgram radix).length w,whole.1,whole.2,
    nF,mF,nBound,mBound,order,cF,dF,endF,matF,tF,?_,?_,leadF,leadG,?_,?_,?_,by omega⟩
  · intro i hi
    change readComplex w.memory (w.indices 15) i = _
    rw [cF,memW]
    exact wordsC i hi
  · intro i hi
    change readComplex w.memory (w.indices 16) i = _
    rw [dF,memW]
    exact wordsD i hi
  · intro x hx
    change w.memory x = initial.memory x
    rw [memW]
    exact memV x hx
  · intro i hi
    exact (ixW i hi).trans (ixV i hi)
  · intro i hi
    exact (regW i hi).trans (regV i (by omega))

end NLAPolynomialFullGcdApplyExecution
end
