module

public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetPrefixWork
public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetStageMetadataWork
public import SpectralRegularisation.Implementation.LocalIterationPolynomialJetLayoutWork
public import SpectralRegularisation.Implementation.LocalIterationCharpolyRootCacheWork

@[expose] public section

/-! The actual numerator prefix followed by both arbitrary-query jet
executions. The four polynomial value/derivative arrays are computed,
kept before the new frontier and available to the six field-array calls.
No polynomial values, derivatives or execution traces are caller inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationScalarCauchyJetJets
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAUniformMatrixScheduler NLALocalIterationScalarCauchyJetProgram
  NLALocalIterationScalarCauchyJetData NLALocalIterationScalarCauchyJetCache
  NLALocalIterationScalarCauchyJetLayout NLALocalIterationScalarCauchyJetStageMetadata

def nValues (n m B : ℕ) : ℕ :=
  NLALocalIterationPolynomialJetProgram.valueBase (capacity n) m (numeratorEnd n B)
def nDerivatives (n m B : ℕ) : ℕ :=
  NLALocalIterationPolynomialJetProgram.derivativeBase (capacity n) m (numeratorEnd n B)
def qValues (n m B : ℕ) : ℕ :=
  NLALocalIterationPolynomialJetProgram.valueBase (capacity n) m (firstJetEnd n m B)
def qDerivatives (n m B : ℕ) : ℕ :=
  NLALocalIterationPolynomialJetProgram.derivativeBase (capacity n) m (firstJetEnd n m B)

theorem first_spans (n m B : ℕ) : nValues n m B+2*m ≤ firstJetEnd n m B ∧
    nDerivatives n m B+2*m ≤ firstJetEnd n m B := by
  have h:=NLALocalIterationPolynomialJetLayout.jet_bounds (capacity n) m (numeratorEnd n B)
  exact ⟨h.2.2.1.trans h.2.1,h.2.2.2⟩

theorem second_spans (n m B : ℕ) : qValues n m B+2*m ≤ secondJetEnd n m B ∧
    qDerivatives n m B+2*m ≤ secondJetEnd n m B := by
  have h:=NLALocalIterationPolynomialJetLayout.jet_bounds (capacity n) m (firstJetEnd n m B)
  exact ⟨h.2.2.1.trans h.2.1,h.2.2.2⟩

structure Result (initial final : MachineState) : Prop where
  cache : Cache (order initial) (queries initial) (initial.indices 15) (initial.indices 16)
    (initial.indices 17) (initial.indices 18) (NLALocalIterationScalarCauchyJetData.frontier initial) final
  numerator_values_pointer : final.indices 112020=nValues (order initial) (queries initial)
    (NLALocalIterationScalarCauchyJetData.frontier initial)
  numerator_derivatives_pointer : final.indices 112021=nDerivatives (order initial) (queries initial)
    (NLALocalIterationScalarCauchyJetData.frontier initial)
  denominator_values_pointer : final.indices 15=qValues (order initial) (queries initial)
    (NLALocalIterationScalarCauchyJetData.frontier initial)
  denominator_derivatives_pointer : final.indices 16=qDerivatives (order initial) (queries initial)
    (NLALocalIterationScalarCauchyJetData.frontier initial)
  frontier : final.indices 17=secondJetEnd (order initial) (queries initial)
    (NLALocalIterationScalarCauchyJetData.frontier initial)
  numerator_values : ∀ j<queries initial,
    readComplex final.memory (nValues (order initial) (queries initial)
      (NLALocalIterationScalarCauchyJetData.frontier initial)) j=
    (NLAScalarCauchyNumeratorAlgebra.numerator (order initial)
      (poleWords initial) (leftWords initial) (rightWords initial)).eval (queryWords initial j)
  numerator_derivatives : ∀ j<queries initial,
    readComplex final.memory (nDerivatives (order initial) (queries initial)
      (NLALocalIterationScalarCauchyJetData.frontier initial)) j=
    (NLAScalarCauchyNumeratorAlgebra.numerator (order initial)
      (poleWords initial) (leftWords initial) (rightWords initial)).derivative.eval (queryWords initial j)
  denominator_values : ∀ j<queries initial,
    readComplex final.memory (qValues (order initial) (queries initial)
      (NLALocalIterationScalarCauchyJetData.frontier initial)) j=
    (NLAPolynomialInterpolationAlgebra.pointProduct (order initial) (poleWords initial)).eval (queryWords initial j)
  denominator_derivatives : ∀ j<queries initial,
    readComplex final.memory (qDerivatives (order initial) (queries initial)
      (NLALocalIterationScalarCauchyJetData.frontier initial)) j=
    (NLAPolynomialInterpolationAlgebra.pointProduct (order initial) (poleWords initial)).derivative.eval (queryWords initial j)
  memory : ∀ x,x<NLALocalIterationScalarCauchyJetData.frontier initial ∨
    secondJetEnd (order initial) (queries initial) (NLALocalIterationScalarCauchyJetData.frontier initial) ≤ x →
    final.memory x=initial.memory x
  indices : ∀ i,42110 ≤ i → (i < 99000 ∨ 99100 ≤ i) →
    (i < 112000 ∨ 112200 ≤ i) → final.indices i=initial.indices i
  registers : ∀ i,32 ≤ i → final.registers i=initial.registers i

theorem denominator_setup_frame (s : MachineState) (i : ℕ)
    (hi : 42110 ≤ i) (hout : i < 112000 ∨ 112200 ≤ i) :
    (run denominatorJetAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [denominatorJetAssignments,destination]
  omega

theorem jets_trace (initial : MachineState) (hBefore : SourcesBefore initial) :
    ∃ ticks final,ChainExecution (sources.take 6) initial ticks final ∧
      ticks ≤ 26*order initial+NLAFFTClientPolynomialWeightedTreeExecution.treeClock 32 (order initial)+
        2*NLALocalIterationPolynomialJetProgram.clock (capacity (order initial)) (queries initial)+60 ∧
      Result initial final := by
  let n:=order initial
  let m:=queries initial
  let B:=NLALocalIterationScalarCauchyJetData.frontier initial
  let N:=NLAScalarCauchyNumeratorAlgebra.numerator n (poleWords initial) (leftWords initial) (rightWords initial)
  let Q:=NLAPolynomialInterpolationAlgebra.pointProduct n (poleWords initial)
  obtain ⟨t0,ready,hTrace0,ht0,hReady⟩:=NLALocalIterationScalarCauchyJetPrefix.prefix_trace initial hBefore
  have hB0 : B ≤ numeratorEnd n B:=numeratorEnd_ge n B
  have hGeom1:=NLALocalIterationPolynomialJetLayout.jet_bounds (capacity n) m (numeratorEnd n B)
  have hGeom2:=NLALocalIterationPolynomialJetLayout.jet_bounds (capacity n) m (firstJetEnd n m B)
  have hE01 : numeratorEnd n B ≤ firstJetEnd n m B:=hGeom1.1.trans hGeom1.2.1
  have hE12 : firstJetEnd n m B ≤ secondJetEnd n m B:=hGeom2.1.trans hGeom2.2.1
  obtain ⟨t1,j1,he1,hh1,hp1,ht1,hJ1⟩:=NLALocalIterationPolynomialJetExecution.jetProgram_correct
    (capacity n) m (numeratorSource n B) (initial.indices 18) (numeratorEnd n B) N
    (queryWords initial) (numerator_degree n _ _ _) (source_spans n B).2
    (hBefore.query.trans hB0) {ready with pc:=0} rfl
    hReady.count hReady.query_count hReady.source hReady.query_source hReady.arena
    hReady.numerator_words hReady.query_words
  have cJ1 : Cache n m (initial.indices 15) (initial.indices 16)
      (initial.indices 17) (initial.indices 18) B j1 :=
    hReady.cache.transfer (fun i hi hj=>hJ1.indices i (by omega) (Or.inr (by omega)))
  have hCapJ1 : j1.indices 112010=capacity n:=
    (hJ1.indices 112010 (by decide) (by decide)).trans hReady.capacity
  have hQJ1 : j1.indices 112011=denominatorSource n B:=
    (hJ1.indices 112011 (by decide) (by decide)).trans hReady.denominator
  have hLow1 : ∀ x,x<numeratorEnd n B → j1.memory x=ready.memory x :=
    fun x hx=>hJ1.memory x (Or.inl hx)
  let v:=run denominatorJetAssignments {j1 with pc:=0}
  obtain ⟨heV,hhV,hpV⟩:=program_correct denominatorJetAssignments {j1 with pc:=0} rfl
  have hmV : v.memory=j1.memory:=run_memory _ _
  obtain ⟨cv,hNV,hND,hv0,hv1,hv15,hv16,hv17⟩:=denominator_values
    (s:={j1 with pc:=0}) (cJ1.transfer (fun _ _ _=>rfl))
    (nValues n m B) (nDerivatives n m B) (firstJetEnd n m B)
    hCapJ1 hQJ1 hJ1.value_pointer hJ1.derivative_pointer hJ1.frontier
  have hQWordsV : ∀ i<capacity n,readComplex v.memory (denominatorSource n B) i=Q.coeff i := by
    intro i hi
    rw [hmV]
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame ready.memory j1.memory
      (denominatorSource n B) (capacity n) (numeratorEnd n B) hLow1 (source_spans n B).1 i hi).trans
      (hReady.denominator_words i hi)
  have hQueryV : ∀ j<m,readComplex v.memory (initial.indices 18) j=queryWords initial j := by
    intro j hj
    rw [hmV]
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame ready.memory j1.memory
      (initial.indices 18) m (numeratorEnd n B) hLow1 (hBefore.query.trans hB0) j hj).trans
      (hReady.query_words j hj)
  obtain ⟨t2,j2,he2,hh2,hp2,ht2,hJ2⟩:=NLALocalIterationPolynomialJetExecution.jetProgram_correct
    (capacity n) m (denominatorSource n B) (initial.indices 18) (firstJetEnd n m B) Q
    (queryWords initial) (denominator_degree n _) ((source_spans n B).1.trans hE01)
    (hBefore.query.trans (hB0.trans hE01)) {v with pc:=0} rfl
    hv0 hv1 hv15 hv16 hv17 hQWordsV hQueryV
  have cJ2 : Cache n m (initial.indices 15) (initial.indices 16)
      (initial.indices 17) (initial.indices 18) B j2 :=
    cv.transfer (fun i hi hj=>hJ2.indices i (by omega) (Or.inr (by omega)))
  have hLow2 : ∀ x,x<firstJetEnd n m B → j2.memory x=j1.memory x :=
    fun x hx=>(hJ2.memory x (Or.inl hx)).trans (congrFun hmV x)
  have hTail : ChainExecution [NLALocalIterationPolynomialJetProgram.jetProgram,
      program denominatorJetAssignments,NLALocalIterationPolynomialJetProgram.jetProgram]
      ready (t1+1+(6+1+(t2+1+0))) j2 :=
    ChainExecution.cons _ _ ready j1 j2 t1 _ he1 hh1
      (ChainExecution.cons _ _ j1 v j2 6 _ heV hhV
      (ChainExecution.cons _ [] v j2 j2 t2 0 he2 hh2 (ChainExecution.nil j2)))
  let ticks:=t0+(t1+1+(6+1+(t2+1+0)))
  have hAll : ChainExecution (sources.take 6) initial ticks j2:=
    NLALocalIterationCharpolyRootCache.chain_append hTrace0 hTail
  have ht0' : t0 ≤ 26*n+NLAFFTClientPolynomialWeightedTreeExecution.treeClock 32 n+51:=ht0
  have hClock : ticks ≤ 26*n+NLAFFTClientPolynomialWeightedTreeExecution.treeClock 32 n+
      2*NLALocalIterationPolynomialJetProgram.clock (capacity n) m+60 := by
    dsimp [ticks]
    omega
  refine ⟨ticks,j2,hAll,hClock,cJ2,
    (hJ2.indices 112020 (by decide) (by decide)).trans hNV,
    (hJ2.indices 112021 (by decide) (by decide)).trans hND,
    hJ2.value_pointer,hJ2.derivative_pointer,hJ2.frontier,?_,?_,hJ2.values,hJ2.derivatives,?_,?_,?_⟩
  · intro j hj
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame j1.memory j2.memory
      (nValues n m B) m (firstJetEnd n m B) hLow2 (first_spans n m B).1 j hj).trans
      (hJ1.values j hj)
  · intro j hj
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame j1.memory j2.memory
      (nDerivatives n m B) m (firstJetEnd n m B) hLow2 (first_spans n m B).2 j hj).trans
      (hJ1.derivatives j hj)
  · intro x hx
    have h2 : x<firstJetEnd n m B ∨ secondJetEnd n m B ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl (hx.trans_le (hB0.trans hE01))
      · exact Or.inr hx
    have h1 : x<numeratorEnd n B ∨ firstJetEnd n m B ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl (hx.trans_le hB0)
      · exact Or.inr (hE12.trans hx)
    have h0 : x<B ∨ numeratorEnd n B ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr ((hE01.trans hE12).trans hx)
    exact (hJ2.memory x h2).trans ((congrFun hmV x).trans
      ((hJ1.memory x h1).trans (hReady.memory x h0)))
  · intro i hi h99 h112
    exact (hJ2.indices i (by omega) h99).trans
      ((denominator_setup_frame _ i hi h112).trans
      ((hJ1.indices i (by omega) h99).trans (hReady.indices i hi h112)))
  · intro i hi
    exact (hJ2.registers i hi).trans ((congrFun (run_reals denominatorJetAssignments _) i).trans
      ((hJ1.registers i hi).trans (hReady.registers i hi)))

end NLALocalIterationScalarCauchyJetJets
end
