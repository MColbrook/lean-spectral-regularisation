module

public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetBinaryStagesWork

@[expose] public section

/-! Six actual allocated field-array calls finish the rational Cauchy jet.
This internal tail consumes the result constructed by jets_trace. The
whole-program endpoint constructs that result from raw source words. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationScalarCauchyJetTail
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAUniformMatrixScheduler NLALocalIterationScalarCauchyJetProgram
  NLALocalIterationScalarCauchyJetData NLALocalIterationScalarCauchyJetCache
  NLALocalIterationScalarCauchyJetLayout NLALocalIterationScalarCauchyJetStageMetadata
  NLALocalIterationScalarCauchyJetJets NLALocalIterationScalarCauchyJetBinaryStages

theorem tail_trace (initial s : MachineState)
    (hJ : NLALocalIterationScalarCauchyJetJets.Result initial s) (hAway : Away initial) :
    ∃ ticks final,ChainExecution (sources.drop 6) s ticks final ∧
      ticks ≤ 158*queries initial+177 ∧
      NLALocalIterationScalarCauchyJetData.Result initial final := by
  let n:=order initial
  let m:=queries initial
  let B:=NLALocalIterationScalarCauchyJetData.frontier initial
  let E:=secondJetEnd n m B
  let N:=NLAScalarCauchyNumeratorAlgebra.numerator n (poleWords initial) (leftWords initial) (rightWords initial)
  let Q:=NLAPolynomialInterpolationAlgebra.pointProduct n (poleWords initial)
  let nv:ℕ→ℂ:=fun j=>N.eval (queryWords initial j)
  let nd:ℕ→ℂ:=fun j=>N.derivative.eval (queryWords initial j)
  let qv:ℕ→ℂ:=fun j=>Q.eval (queryWords initial j)
  let qd:ℕ→ℂ:=fun j=>Q.derivative.eval (queryWords initial j)
  have hE12 : firstJetEnd n m B ≤ E := by
    have h:=NLALocalIterationPolynomialJetLayout.jet_bounds (capacity n) m (firstJetEnd n m B)
    exact h.1.trans h.2.1
  have hB0 : B ≤ E := by
    have h:=NLALocalIterationPolynomialJetLayout.jet_bounds (capacity n) m (numeratorEnd n B)
    exact (numeratorEnd_ge n B).trans ((h.1.trans h.2.1).trans hE12)
  have hNVSpan : nValues n m B+2*m ≤ E:=(first_spans n m B).1.trans hE12
  have hNDSpan : nDerivatives n m B+2*m ≤ E:=(first_spans n m B).2.trans hE12
  have hQVSpan : qValues n m B+2*m ≤ E:=(second_spans n m B).1
  have hQDSpan : qDerivatives n m B+2*m ≤ E:=(second_spans n m B).2
  have hDen : ∀ j<m,qv j≠0 := by
    intro j hj
    exact NLAScalarCauchyNumeratorAlgebra.denominator_ne_zero n (poleWords initial)
      (queryWords initial j) (hAway j hj)
  have original_words (t : MachineState) (hLow : ∀ z,z<E → t.memory z=s.memory z)
      (base : ℕ) (w : ℕ→ℂ) (hSpan : base+2*m ≤ E)
      (hWords : ∀ i<m,readComplex s.memory base i=w i) :
      ∀ i<m,readComplex t.memory base i=w i := by
    intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory t.memory
      base m E hLow hSpan i hi).trans (hWords i hi)
  have resetCore (t : MachineState)
      (c : CoreCache n m (initial.indices 15) (initial.indices 16)
        (initial.indices 17) (initial.indices 18) B t) :
      CoreCache n m (initial.indices 15) (initial.indices 16)
        (initial.indices 17) (initial.indices 18) B {t with pc:=0} :=
    c.transfer (fun _ _ _=>rfl)
  obtain ⟨cf,hNV,hND,hQV,hQD,hE,hf0,hf15,hf16,hf17⟩:=first_product_values
    (s:={s with pc:=0}) (hJ.cache.transfer (fun _ _ _=>rfl))
    (nValues n m B) (nDerivatives n m B) (qValues n m B) (qDerivatives n m B) E
    hJ.numerator_values_pointer hJ.numerator_derivatives_pointer
    hJ.denominator_values_pointer hJ.denominator_derivatives_pointer hJ.frontier
  have cFirst : CoreCache n m (initial.indices 15) (initial.indices 16)
      (initial.indices 17) (initial.indices 18) B (run firstProductAssignments {s with pc:=0}) :=
    ⟨cf,hNV,hND,hQV,hQD,hE⟩
  obtain ⟨t1,s1,hT1,ht1,c1,r1⟩:=call_trace .product firstProductAssignments n m
    (initial.indices 15) (initial.indices 16) (initial.indices 17) (initial.indices 18) B
    (nDerivatives n m B) (qValues n m B) E nd qv s cFirst hf0 hf15 hf16 hf17
    hNDSpan hQVSpan trivial hJ.numerator_derivatives hJ.denominator_values
  have hLow1 : ∀ z,z<E → s1.memory z=s.memory z:=fun z hz=>call_memory r1 z (Or.inl hz)
  have cSecond : CoreCache n m (initial.indices 15) (initial.indices 16)
      (initial.indices 17) (initial.indices 18) B (run secondProductAssignments {s1 with pc:=0}) :=
    (resetCore _ c1).after_setup _ (by simp [secondProductAssignments,destination,coreAddresses,cacheAddresses])
  obtain ⟨t2,s2,hT2,ht2,c2,r2⟩:=call_trace .product secondProductAssignments n m
    (initial.indices 15) (initial.indices 16) (initial.indices 17) (initial.indices 18) B
    (nValues n m B) (qDerivatives n m B) (E+2*m) nv qd s1 cSecond
    (by simp [run,secondProductAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c1.zero,c1.queries])
    (by simp [run,secondProductAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c1.zero,c1.n_values])
    (by simp [run,secondProductAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c1.zero,c1.q_derivatives])
    (by simp [run,secondProductAssignments,applyAssignment,destination,NLANaturalIndexCode.value,r1.frontier])
    (by omega) (by omega) trivial
    (original_words _ hLow1 _ _ hNVSpan hJ.numerator_values)
    (original_words _ hLow1 _ _ hQDSpan hJ.denominator_derivatives)
  have hLow2 : ∀ z,z<E → s2.memory z=s.memory z:=fun z hz=>
    (call_memory r2 z (Or.inl (by omega))).trans (hLow1 z hz)
  have hProduct1 : ∀ i<m,readComplex s2.memory E i=nd i*qv i := by
    intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s1.memory s2.memory E m
      (E+2*m) (fun z hz=>call_memory r2 z (Or.inl hz)) le_rfl i hi).trans (r1.values i hi)
  have hP1 : s2.indices 112025=E := by
    rw [r2.indices 112025 (by decide) (by decide)]
    simp [run,secondProductAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c1.zero,r1.pointer]
  have cDifference : CoreCache n m (initial.indices 15) (initial.indices 16)
      (initial.indices 17) (initial.indices 18) B (run differenceAssignments {s2 with pc:=0}) :=
    (resetCore _ c2).after_setup _ (by simp [differenceAssignments,destination,coreAddresses,cacheAddresses])
  obtain ⟨t3,s3,hT3,ht3,c3,r3⟩:=call_trace .difference differenceAssignments n m
    (initial.indices 15) (initial.indices 16) (initial.indices 17) (initial.indices 18) B
    E (E+2*m) (E+4*m) (fun i=>nd i*qv i) (fun i=>nv i*qd i) s2 cDifference
    (by simp [run,differenceAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c2.zero,c2.queries])
    (by simp [run,differenceAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c2.zero,hP1])
    (by simp [run,differenceAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c2.zero,r2.pointer])
    (by simp [run,differenceAssignments,applyAssignment,destination,NLANaturalIndexCode.value,r2.frontier];omega)
    (by omega) (by omega) trivial hProduct1 r2.values
  have hLow3 : ∀ z,z<E → s3.memory z=s.memory z:=fun z hz=>
    (call_memory r3 z (Or.inl (by omega))).trans (hLow2 z hz)
  have cSquare : CoreCache n m (initial.indices 15) (initial.indices 16)
      (initial.indices 17) (initial.indices 18) B (run squareAssignments {s3 with pc:=0}) :=
    (resetCore _ c3).after_setup _ (by simp [squareAssignments,destination,coreAddresses,cacheAddresses])
  obtain ⟨t4,s4,hT4,ht4,c4,r4⟩:=call_trace .product squareAssignments n m
    (initial.indices 15) (initial.indices 16) (initial.indices 17) (initial.indices 18) B
    (qValues n m B) (qValues n m B) (E+6*m) qv qv s3 cSquare
    (by simp [run,squareAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c3.zero,c3.queries])
    (by simp [run,squareAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c3.zero,c3.q_values])
    (by simp [run,squareAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c3.zero,c3.q_values])
    (by simp [run,squareAssignments,applyAssignment,destination,NLANaturalIndexCode.value,r3.frontier];omega)
    (by omega) (by omega) trivial
    (original_words _ hLow3 _ _ hQVSpan hJ.denominator_values)
    (original_words _ hLow3 _ _ hQVSpan hJ.denominator_values)
  have hLow4 : ∀ z,z<E → s4.memory z=s.memory z:=fun z hz=>
    (call_memory r4 z (Or.inl (by omega))).trans (hLow3 z hz)
  have hWronskian : ∀ i<m,readComplex s4.memory (E+4*m) i=nd i*qv i-nv i*qd i := by
    intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s3.memory s4.memory (E+4*m) m
      (E+6*m) (fun z hz=>call_memory r4 z (Or.inl hz)) (by omega) i hi).trans (r3.values i hi)
  have hW : s4.indices 112027=E+4*m := by
    rw [r4.indices 112027 (by decide) (by decide)]
    simp [run,squareAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c3.zero,r3.pointer]
  have cDerivative : CoreCache n m (initial.indices 15) (initial.indices 16)
      (initial.indices 17) (initial.indices 18) B (run derivativeDivideAssignments {s4 with pc:=0}) :=
    (resetCore _ c4).after_setup _ (by simp [derivativeDivideAssignments,destination,coreAddresses,cacheAddresses])
  obtain ⟨t5,s5,hT5,ht5,c5,r5⟩:=call_trace .quotient derivativeDivideAssignments n m
    (initial.indices 15) (initial.indices 16) (initial.indices 17) (initial.indices 18) B
    (E+4*m) (E+6*m) (E+8*m) (fun i=>nd i*qv i-nv i*qd i) (fun i=>qv i*qv i) s4 cDerivative
    (by simp [run,derivativeDivideAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c4.zero,c4.queries])
    (by simp [run,derivativeDivideAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c4.zero,hW])
    (by simp [run,derivativeDivideAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c4.zero,r4.pointer])
    (by simp [run,derivativeDivideAssignments,applyAssignment,destination,NLANaturalIndexCode.value,r4.frontier];omega)
    (by omega) (by omega) (by intro i hi;exact mul_ne_zero (hDen i hi) (hDen i hi))
    hWronskian r4.values
  have hLow5 : ∀ z,z<E → s5.memory z=s.memory z:=fun z hz=>
    (call_memory r5 z (Or.inl (by omega))).trans (hLow4 z hz)
  have cValue : CoreCache n m (initial.indices 15) (initial.indices 16)
      (initial.indices 17) (initial.indices 18) B (run valueDivideAssignments {s5 with pc:=0}) :=
    (resetCore _ c5).after_setup _ (by simp [valueDivideAssignments,destination,coreAddresses,cacheAddresses])
  obtain ⟨t6,s6,hT6,ht6,c6,r6⟩:=call_trace .quotient valueDivideAssignments n m
    (initial.indices 15) (initial.indices 16) (initial.indices 17) (initial.indices 18) B
    (nValues n m B) (qValues n m B) (E+10*m) nv qv s5 cValue
    (by simp [run,valueDivideAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c5.zero,c5.queries])
    (by simp [run,valueDivideAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c5.zero,c5.n_values])
    (by simp [run,valueDivideAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c5.zero,c5.q_values])
    (by simp [run,valueDivideAssignments,applyAssignment,destination,NLANaturalIndexCode.value,r5.frontier];omega)
    (by omega) (by omega) hDen
    (original_words _ hLow5 _ _ hNVSpan hJ.numerator_values)
    (original_words _ hLow5 _ _ hQVSpan hJ.denominator_values)
  have hDerivativePointer : s6.indices 112029=E+8*m := by
    rw [r6.indices 112029 (by decide) (by decide)]
    simp [run,valueDivideAssignments,applyAssignment,destination,NLANaturalIndexCode.value,c5.zero,r5.pointer]
  let final:=run returnAssignments {s6 with pc:=0}
  obtain ⟨heF,hhF,hpF⟩:=program_correct returnAssignments {s6 with pc:=0} rfl
  have hmF : final.memory=s6.memory:=run_memory _ _
  have hFinalFields : final.indices 0=m ∧ final.indices 15=E+10*m ∧
      final.indices 16=E+8*m ∧ final.indices 17=E+12*m := by
    simp [final,run,returnAssignments,applyAssignment,destination,NLANaturalIndexCode.value,
      c6.zero,hDerivativePointer,r6.count,r6.pointer,r6.frontier]
    omega
  have hTR : ChainExecution [program returnAssignments] s6 2 final :=
    ChainExecution.cons _ [] s6 final final 1 0 heF hhF (ChainExecution.nil final)
  let ticks:=t1+(t2+(t3+(t4+(t5+(t6+2)))))
  have hTrace : ChainExecution (sources.drop 6) s ticks final :=
    NLALocalIterationCharpolyRootCache.chain_append hT1
      (NLALocalIterationCharpolyRootCache.chain_append hT2
      (NLALocalIterationCharpolyRootCache.chain_append hT3
      (NLALocalIterationCharpolyRootCache.chain_append hT4
      (NLALocalIterationCharpolyRootCache.chain_append hT5
      (NLALocalIterationCharpolyRootCache.chain_append hT6 hTR)))))
  change t1 ≤ 26*m+32 at ht1
  change t2 ≤ 26*m+29 at ht2
  change t3 ≤ 18*m+27 at ht3
  change t4 ≤ 26*m+29 at ht4
  change t5 ≤ 31*m+29 at ht5
  change t6 ≤ 31*m+29 at ht6
  refine ⟨ticks,final,hTrace,by dsimp [ticks];omega,?_⟩
  refine ⟨hFinalFields.1,hFinalFields.2.1,hFinalFields.2.2.1,hFinalFields.2.2.2,?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [hFinalFields.2.1,hmF]
    exact (r6.values j hj).trans (NLAScalarCauchyNumeratorAlgebra.numerator_div_denominator n
      (poleWords initial) (leftWords initial) (rightWords initial) (queryWords initial j) (hAway j hj))
  · intro j hj
    rw [hFinalFields.2.2.1,hmF]
    have hRead:=NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s5.memory s6.memory
      (E+8*m) m (E+10*m) (fun z hz=>call_memory r6 z (Or.inl hz)) (by omega) j hj
    rw [hRead,r5.values j hj]
    change (nd j*qv j-nv j*qd j)/(qv j*qv j)=_
    rw [←pow_two]
    exact NLALocalIterationCauchyDerivativeAlgebra.derivative_quotient n (poleWords initial)
      (leftWords initial) (rightWords initial) (queryWords initial j) (hAway j hj)
  · intro z hz
    change z<B ∨ E+12*m ≤ z at hz
    rw [hmF]
    have outside (a : ℕ) (hEA : E ≤ a) (hAF : a+2*m ≤ E+12*m) : z<a ∨ a+2*m ≤ z := by
      rcases hz with hz|hz
      · exact Or.inl (hz.trans_le (hB0.trans hEA))
      · exact Or.inr (hAF.trans hz)
    have hStart : z<B ∨ E ≤ z := by
      rcases hz with hz|hz
      · exact Or.inl hz
      · exact Or.inr (by omega)
    exact (call_memory r6 z (outside _ (by omega) (by omega))).trans
      ((call_memory r5 z (outside _ (by omega) (by omega))).trans
      ((call_memory r4 z (outside _ (by omega) (by omega))).trans
      ((call_memory r3 z (outside _ (by omega) (by omega))).trans
      ((call_memory r2 z (outside _ (by omega) (by omega))).trans
      ((call_memory r1 z (outside _ (by omega) (by omega))).trans (hJ.memory z hStart))))))
  · intro i hi h99 h112
    have argFrame (args : List Assignment)
        (hArgs : args=firstProductAssignments ∨ args=secondProductAssignments ∨
          args=differenceAssignments ∨ args=squareAssignments ∨
          args=derivativeDivideAssignments ∨ args=valueDivideAssignments) :
        ∀ a∈args,destination a<42110 ∨ (112000 ≤ destination a ∧ destination a<112200) := by
      rcases hArgs with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [firstProductAssignments,secondProductAssignments,differenceAssignments,
          squareAssignments,derivativeDivideAssignments,valueDivideAssignments,destination]
    have hRet : final.indices i=s6.indices i := by
      apply run_index_outside
      simp [returnAssignments,destination]
      omega
    exact hRet.trans ((call_frame (argFrame _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) r6 i hi h112).trans
      ((call_frame (argFrame _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) r5 i hi h112).trans
      ((call_frame (argFrame _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) r4 i hi h112).trans
      ((call_frame (argFrame _ (Or.inr (Or.inr (Or.inl rfl)))) r3 i hi h112).trans
      ((call_frame (argFrame _ (Or.inr (Or.inl rfl))) r2 i hi h112).trans
      ((call_frame (argFrame _ (Or.inl rfl)) r1 i hi h112).trans
      (hJ.indices i hi h99 (by omega))))))))
  · intro i hi
    exact (congrFun (run_reals returnAssignments _) i).trans
      ((call_reals r6 i (by omega)).trans ((call_reals r5 i (by omega)).trans
      ((call_reals r4 i (by omega)).trans ((call_reals r3 i (by omega)).trans
      ((call_reals r2 i (by omega)).trans ((call_reals r1 i (by omega)).trans (hJ.registers i hi)))))))

end NLALocalIterationScalarCauchyJetTail
end
