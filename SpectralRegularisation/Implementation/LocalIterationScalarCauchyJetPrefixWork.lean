module

public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetCacheWork
public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetLayoutWork

@[expose] public section

/-! Actual first three stages of the fixed nineteen-stage Cauchy-jet
consumer. Source words and their spans are the only premises. Numerator,
denominator, their coefficient tables, their actual pointers and the full
charged trace are derived internally, including zero pole/query counts. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationScalarCauchyJetPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAUniformMatrixScheduler NLALocalIterationScalarCauchyJetProgram
  NLALocalIterationScalarCauchyJetData NLALocalIterationScalarCauchyJetCache
  NLALocalIterationScalarCauchyJetLayout

structure Result (initial ready : MachineState) : Prop where
  cache : Cache (order initial) (queries initial) (initial.indices 15) (initial.indices 16)
    (initial.indices 17) (initial.indices 18) (NLALocalIterationScalarCauchyJetData.frontier initial) ready
  capacity : ready.indices 112010=NLALocalIterationScalarCauchyJetProgram.capacity (order initial)
  denominator : ready.indices 112011=denominatorSource (order initial)
    (NLALocalIterationScalarCauchyJetData.frontier initial)
  numerator : ready.indices 112012=numeratorSource (order initial)
    (NLALocalIterationScalarCauchyJetData.frontier initial)
  published_end : ready.indices 112013=numeratorEnd (order initial)
    (NLALocalIterationScalarCauchyJetData.frontier initial)
  count : ready.indices 0=NLALocalIterationScalarCauchyJetProgram.capacity (order initial)
  query_count : ready.indices 1=queries initial
  source : ready.indices 15=numeratorSource (order initial)
    (NLALocalIterationScalarCauchyJetData.frontier initial)
  query_source : ready.indices 16=initial.indices 18
  arena : ready.indices 17=numeratorEnd (order initial)
    (NLALocalIterationScalarCauchyJetData.frontier initial)
  numerator_words : ∀ i<NLALocalIterationScalarCauchyJetProgram.capacity (order initial),
    readComplex ready.memory (numeratorSource (order initial)
      (NLALocalIterationScalarCauchyJetData.frontier initial)) i=
    (NLAScalarCauchyNumeratorAlgebra.numerator (order initial)
      (poleWords initial) (leftWords initial) (rightWords initial)).coeff i
  denominator_words : ∀ i<NLALocalIterationScalarCauchyJetProgram.capacity (order initial),
    readComplex ready.memory (denominatorSource (order initial)
      (NLALocalIterationScalarCauchyJetData.frontier initial)) i=
    (NLAPolynomialInterpolationAlgebra.pointProduct (order initial) (poleWords initial)).coeff i
  query_words : ∀ j<queries initial,readComplex ready.memory (initial.indices 18) j=queryWords initial j
  memory : ∀ x,x<NLALocalIterationScalarCauchyJetData.frontier initial ∨
    numeratorEnd (order initial) (NLALocalIterationScalarCauchyJetData.frontier initial) ≤ x →
    ready.memory x=initial.memory x
  indices : ∀ i,42110 ≤ i → (i < 112000 ∨ 112200 ≤ i) → ready.indices i=initial.indices i
  registers : ∀ i,32 ≤ i → ready.registers i=initial.registers i

theorem setup_frame (args : List Assignment) (s : MachineState)
    (hArgs : args=saveAssignments ∨ args=numeratorJetAssignments) (i : ℕ)
    (hi : 42110 ≤ i) (hout : i < 112000 ∨ 112200 ≤ i) :
    (run args s).indices i=s.indices i := by
  apply run_index_outside
  rcases hArgs with rfl|rfl <;>
    simp [saveAssignments,numeratorJetAssignments,destination] <;> omega

theorem prefix_trace (initial : MachineState) (hBefore : SourcesBefore initial) :
    ∃ ticks ready,ChainExecution (sources.take 3) initial ticks ready ∧
      ticks ≤ 26*order initial+NLAFFTClientPolynomialWeightedTreeExecution.treeClock 32 (order initial)+51 ∧
      Result initial ready := by
  let n:=order initial
  let m:=queries initial
  let B:=NLALocalIterationScalarCauchyJetData.frontier initial
  let u:=run saveAssignments {initial with pc:=0}
  obtain ⟨heU,hhU,hpU⟩:=program_correct saveAssignments {initial with pc:=0} rfl
  have hSave:=save_values {initial with pc:=0}
  have huInputs : NLAFFTClientScalarCauchyNumeratorSetup.Inputs n
      (initial.indices 15) (initial.indices 16) (initial.indices 17) B {u with pc:=0} :=
    hSave.2.transfer _ _ _ _ _ (fun _ _=>rfl)
  have hmU : u.memory=initial.memory:=run_memory _ _
  obtain ⟨tn,num,heN,hhN,hpN,htN,hCap,hQ,hE,hN,hNW,hQW,hmN,hiN,hrNum⟩:=
    NLAFFTClientScalarCauchyNumeratorExecution.rootProgram_allocated 32 n
      (initial.indices 15) (initial.indices 16) (initial.indices 17) B (by decide)
      (poleWords initial) (leftWords initial) (rightWords initial) {u with pc:=0} rfl
      huInputs hBefore.poles hBefore.left hBefore.right
      (by intro i hi;rw [hmU];rfl) (by intro i hi;rw [hmU];rfl) (by intro i hi;rw [hmU];rfl)
  have hQ' : num.indices 3115=denominatorSource n B:=hQ
  have hCap' : num.indices 3114=NLALocalIterationScalarCauchyJetProgram.capacity n:=hCap
  have hN' : num.indices 3116=numeratorSource n B:=hN
  have hE' : num.indices 3120=numeratorEnd n B:=hE
  have htN' : tn ≤ 26*order initial+
      NLAFFTClientPolynomialWeightedTreeExecution.treeClock 32 (order initial)+25:=htN
  have cNum : Cache n m (initial.indices 15) (initial.indices 16)
      (initial.indices 17) (initial.indices 18) B num :=
    hSave.1.transfer (fun i hi hj=>hiN i (by omega))
  let ready:=run numeratorJetAssignments {num with pc:=0}
  obtain ⟨heR,hhR,hpR⟩:=program_correct numeratorJetAssignments {num with pc:=0} rfl
  obtain ⟨cReady,hrCap,hrQ,hrN,hrE,hr0,hr1,hr15,hr16,hr17⟩:=
    numerator_values (s:={num with pc:=0}) (cNum.transfer (fun _ _ _=>rfl))
      (denominatorSource n B) (numeratorSource n B) (numeratorEnd n B) hCap' hQ' hN' hE'
  have hmR : ready.memory=num.memory:=run_memory _ _
  let ticks:=14+1+(tn+1+(9+1+0))
  have hTrace : ChainExecution (sources.take 3) initial ticks ready :=
    ChainExecution.cons _ _ initial u ready 14 _ heU hhU
      (ChainExecution.cons _ _ u num ready tn _ heN hhN
      (ChainExecution.cons _ [] num ready ready 9 0 heR hhR (ChainExecution.nil ready)))
  refine ⟨ticks,ready,hTrace,by dsimp [ticks];omega,?_⟩
  refine ⟨cReady,hrCap,hrQ,hrN,hrE,hr0,hr1,hr15,hr16,hr17,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [hmR]
    have hWord:=hNW i (by rw [hCap'];exact hi)
    simpa only [hN'] using hWord
  · intro i hi
    rw [hmR]
    exact hQW i hi
  · intro j hj
    rw [hmR]
    have hLow : ∀ x,x<B → num.memory x=initial.memory x :=
      fun x hx=>(hmN x (Or.inl hx)).trans (congrFun hmU x)
    exact NLAPolynomialProductTreeLeafLoop.readComplex_low_frame initial.memory num.memory
      (initial.indices 18) m B hLow hBefore.query j hj
  · intro x hx
    exact (congrFun hmR x).trans ((hmN x hx).trans (congrFun hmU x))
  · intro i hi hout
    exact (setup_frame _ _ (Or.inr rfl) i hi hout).trans
      ((hiN i hi).trans (setup_frame _ _ (Or.inl rfl) i hi hout))
  · intro i hi
    exact (congrFun (run_reals numeratorJetAssignments _) i).trans
      ((hrNum i hi).trans (congrFun (run_reals saveAssignments _) i))

end NLALocalIterationScalarCauchyJetPrefix
end
