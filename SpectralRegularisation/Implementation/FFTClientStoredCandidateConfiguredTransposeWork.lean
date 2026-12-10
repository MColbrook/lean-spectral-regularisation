module

/- Attributed actual stored-vector consumer port of StoredCandidateConfiguredTransposeWork;
original strict source SHA256
fd8d176b34bbdb88430793a9545023247712b0ceced0c02bdbd46df21a1ef3a6. Actual Cauchy calls use
the proved fixed32-capable quotient-FFT backend; internal K is explicit>=32. All runtime
n/r/s, source spans, node injectivities/Away, physical values and original prefix-only
memory/REAL41/Nat58500 frames are retained. Returned scratchStart is not an above-scratch
end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidatePrefixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateConfiguredTranspose
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientStoredCandidateProgram NLAFFTClientStoredCandidateCalls
variable {q R : ℕ}

structure Output (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (next rows cols source output overhead ticks : ℕ) (initial final : MachineState) : Prop where
  execution : execute (candidateProgram K scheme) ticks initial=some final
  pc : final.pc=address K scheme next
  clock : ticks ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock rows cols+overhead
  words : ∀i : Fin rows,∀j : Fin cols,
    readComplex final.memory output (j.val*rows+i.val)=readComplex initial.memory source (i.val*cols+j.val)
  memory : ∀x,(x<output ∨ output+2*rows*cols ≤ x) → final.memory x=initial.memory x
  indices : ∀i,3260 ≤ i → final.indices i=initial.indices i
  reals : ∀i,1 ≤ i → final.registers i=initial.registers i

theorem configured_transpose_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (setup b next rows cols source output : ℕ) (xs : List Assignment)
    (hSetup : setup<14) (hb : b<14)
    (hBlockSetup : block K scheme setup=call K scheme setup b (program xs))
    (hBlock : block K scheme b=call K scheme b next NLAOrdinaryRectangularTransposeProgram.transposeProgram)
    (hDest : ∀a∈xs,destination a<3260) (state : MachineState) (hp : state.pc=address K scheme setup)
    (hInput : NLAOrdinaryRectangularTransposeData.Inputs rows cols source output (prepared K scheme setup b xs state))
    (hSeparate : NLAOrdinaryRectangularTransposeData.Separated rows cols source output) :
    ∃ticks final,Output K scheme next rows cols source output (xs.length+2) ticks state final := by
  let args:=prepared K scheme setup b xs state
  have es : execute (candidateProgram K scheme) (xs.length+1) state=some args :=
    setup_execution K scheme setup b xs hSetup hBlockSetup state hp
  have hm : args.memory=state.memory := prepared_memory K scheme setup b xs state
  obtain ⟨ticks,final,ht⟩:=NLAFFTClientStoredCandidateTransposeStage.transpose_execute K scheme b next rows cols source output
    hb hBlock args rfl hInput hSeparate
  refine ⟨xs.length+1+ticks,final,?_,ht.pc,?_,?_,?_,?_,?_⟩
  · rw [execute_add,es,Option.bind_some]
    exact ht.execution
  · have hc:=ht.clock
    omega
  · simpa only [hm] using ht.words
  · intro x hx
    exact (ht.memory x hx).trans (congrFun hm x)
  · intro i hi
    exact (ht.indices i hi).trans (prepared_high K scheme setup b xs state i (by
      intro a ha he
      have hb:=hDest a ha
      omega))
  · intro i hi
    exact (ht.reals i hi).trans (congrFun (prepared_reals K scheme setup b xs state) i)

end NLAFFTClientStoredCandidateConfiguredTranspose
