module

public import SpectralRegularisation.Implementation.PolynomialFullGcdApplyProgramWork

@[expose] public section

/-! Actual ordinary matrix-table application in the outer full-GCD round.
No output C/D arrays or execution certificate are supplied. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialFullGcdApplyPrefix
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial
open NLAPolynomialDegree NLAPolynomialHalfGcdAlgebra
open NLAPolynomialFirstReturn (sequence sequence_execute tableCount tableSource inputPolynomial)
open NLAPolynomialFullGcdApplyProgram
open NLAPolynomialTransformScalarWriter (TransformWords)
attribute [local irreducible] run

theorem prefixProgram_correct (radix P m t matrix sourceF sourceG frontier : ℕ)
    (hk : 2 ≤ radix) (hP : 0 < P) (hm : m ≤ P) (ht : t ≤ P)
    (T : Transform ℂ) (f g : Polynomial ℂ)
    (ha : T.a.degree < (t : WithBot ℕ)) (hb : T.b.degree < (t : WithBot ℕ))
    (hc : T.c.degree < (t : WithBot ℕ)) (hd : T.d.degree < (t : WithBot ℕ))
    (hf : f.degree < (P : WithBot ℕ)) (hg : g.degree < (m : WithBot ℕ))
    (hMatrix : matrix+8*t ≤ frontier) (hF : sourceF+2*P ≤ frontier) (hG : sourceG+2*m ≤ frontier)
    (initial : MachineState) (hpc : initial.pc = 0)
    (h0 : initial.indices 0 = t) (h15 : initial.indices 15 = matrix)
    (h17 : initial.indices 17 = frontier) (h18 : initial.indices 18 = P) (h19 : initial.indices 19 = m)
    (hFS : initial.indices 12000 = sourceF) (hGS : initial.indices 12001 = sourceG)
    (hTWords : TransformWords initial.memory matrix t T)
    (hFWords : ∀ i < P,readComplex initial.memory sourceF i = f.coeff i)
    (hGWords : ∀ i < m,readComplex initial.memory sourceG i = g.coeff i) :
    let stride := (4+67*radix)*P
    ∃ ticks final,execute (prefixProgram radix) ticks initial = some final ∧ Halted (prefixProgram radix) final ∧
      final.indices 1517 = frontier+12*P ∧ final.indices 1518 = frontier+12*P+2*stride ∧
      final.indices 1519 = 2*P-1 ∧ final.indices 1601 = frontier+12*P+4*stride ∧
      final.indices 12010 = 0 ∧ final.indices 12012 = matrix ∧ final.indices 12013 = t ∧
      final.indices 12014 = P ∧ final.indices 12015 = m ∧
      (∀ i < 2*P-1,readComplex final.memory (frontier+12*P) i = (act T f g).1.coeff i) ∧
      (∀ i < 2*P-1,readComplex final.memory (frontier+12*P+2*stride) i = (act T f g).2.coeff i) ∧
      (∀ x,x < frontier ∨ frontier+12*P+4*stride ≤ x → final.memory x = initial.memory x) ∧
      (∀ i,12020 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i,32 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 4*NLAToomRootExecution.rootClock radix P+44*(2*P-1)+114*P+345 := by
  dsimp only
  let ready := run inputAssignments initial
  obtain ⟨zR,matR,tR,pR,mR,countR,secondR,ptrR,mcountR,fR,gR,frontR,baseR⟩ := input_values initial
  have nReady : ready.indices 1500 = P := countR.trans h18
  have mReady : ready.indices 1501 = m := secondR.trans h19
  have tReady : ready.indices 1609 = t := mcountR.trans h0
  have ptrReady : ready.indices 1608 = matrix := ptrR.trans h15
  have fReady : ready.indices 1502 = sourceF := fR.trans hFS
  have gReady : ready.indices 1503 = sourceG := gR.trans hGS
  have frontReady : ready.indices 1601 = frontier := frontR.trans h17
  have arenaReady : ready.indices 1600 = 0 := baseR
  have sourceCounts : ∀ r < 6,tableCount ready r ≤ P := by
    intro r hr
    interval_cases r <;> simp [tableCount,tReady,nReady,mReady,ht,hm]
  have sourceDegrees : ∀ r < 6,(inputPolynomial T.a T.b T.c T.d f g r).degree < (tableCount ready r : WithBot ℕ) := by
    intro r hr
    interval_cases r
    · simpa [inputPolynomial,tableCount,tReady] using ha
    · simpa [inputPolynomial,tableCount,tReady] using hb
    · simpa [inputPolynomial,tableCount,tReady] using hc
    · simpa [inputPolynomial,tableCount,tReady] using hd
    · simpa [inputPolynomial,tableCount,nReady] using hf
    · simpa [inputPolynomial,tableCount,mReady] using hg
  have sourceBefore : ∀ r < 6,tableSource ready r+2*tableCount ready r ≤ 0+frontier := by
    intro r hr
    interval_cases r <;> simp only [tableSource,tableCount,arenaReady,ptrReady,tReady,nReady,mReady,
      fReady,gReady,zero_add,show (0:ℕ)<4 from by decide,show (1:ℕ)<4 from by decide,
      show (2:ℕ)<4 from by decide,show (3:ℕ)<4 from by decide] <;> norm_num <;> omega
  have sourceWords : ∀ r < 6,∀ i < tableCount ready r,
      readComplex ready.memory (tableSource ready r) i = (inputPolynomial T.a T.b T.c T.d f g r).coeff i := by
    intro r hr i hi
    have mem : ready.memory = initial.memory := run_memory _ _
    interval_cases r
    · simpa only [tableSource,arenaReady,ptrReady,zero_add,mem,inputPolynomial,tableCount,tReady,
        show (0:ℕ)<4 from by decide,ite_true] using hTWords.1 i (by simpa [tableCount,tReady] using hi)
    · simpa [tableSource,arenaReady,ptrReady,tReady,mem,inputPolynomial,tableCount] using hTWords.2.1 i (by simpa [tableCount,tReady] using hi)
    · simpa [tableSource,arenaReady,ptrReady,tReady,mem,inputPolynomial,tableCount] using hTWords.2.2.1 i (by simpa [tableCount,tReady] using hi)
    · simpa [tableSource,arenaReady,ptrReady,tReady,mem,inputPolynomial,tableCount] using hTWords.2.2.2 i (by simpa [tableCount,tReady] using hi)
    · simpa [tableSource,arenaReady,fReady,mem,inputPolynomial,tableCount,nReady] using hFWords i (by simpa [tableCount,nReady] using hi)
    · simpa [tableSource,arenaReady,gReady,mem,inputPolynomial,tableCount,mReady] using hGWords i (by simpa [tableCount,mReady] using hi)
  obtain ⟨tp,v,ep,hp,_,frontV,cV,dV,capV,wordsC,wordsD,memV,ixV,regV,costV⟩ :=
    NLAPolynomialFirstReturn.paddedProgram_correct radix P 0 frontier hk hP T.a T.b T.c T.d f g
      {ready with pc := 0} rfl nReady baseR frontReady sourceCounts sourceDegrees sourceBefore sourceWords
  obtain ⟨ea,ha,_⟩ := program_correct inputAssignments initial hpc
  have whole := sequence_execute (program inputAssignments) (NLAPolynomialFirstReturn.paddedProgram radix)
    13 tp initial ready v ea ha ep hp
  have kept (i : ℕ) (hi : 12010 ≤ i) : v.indices i = ready.indices i := by
    apply ixV <;> omega
  refine ⟨13+1+tp,relocateState (program inputAssignments).length v,whole.1,whole.2,
    ?_,?_,capV,frontV,(kept _ (by decide)).trans zR,
    (kept _ (by decide)).trans (matR.trans h15),(kept _ (by decide)).trans (tR.trans h0),
    (kept _ (by decide)).trans (pR.trans h18),(kept _ (by decide)).trans (mR.trans h19),?_,?_,?_,?_,?_,by omega⟩
  · exact cV
  · exact dV
  · simpa only [act,zero_add,relocateState] using wordsC
  · simpa only [act,zero_add,relocateState] using wordsD
  · intro x hx
    exact (memV x (by simpa only [zero_add] using hx)).trans (congrFun (run_memory inputAssignments initial) x)
  · intro i hi
    exact (kept i (by omega)).trans (input_frame initial i hi)
  · intro i hi
    exact (regV i hi).trans (congrFun (run_reals inputAssignments initial) i)

end NLAPolynomialFullGcdApplyPrefix
end
