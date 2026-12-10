module

/- Attributed actual stored-vector consumer port of StoredCandidateConfiguredDenseWork;
original strict source SHA256
9a9ce101cebb8ede8715dbbd0c3a17713dc0f3aed592d8b4717531ba97eb1290. Actual Cauchy calls use
the proved fixed32-capable quotient-FFT backend; internal K is explicit>=32. All runtime
n/r/s, source spans, node injectivities/Away, physical values and original prefix-only
memory/REAL41/Nat58500 frames are retained. Returned scratchStart is not an above-scratch
end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidatePrefixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateConfiguredDense
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientCauchyDenseTailData NLACauchyDenseDomain NLAFFTClientCauchyDenseCanonicalData
open NLAFFTClientStoredCandidateAlgebra NLAFFTClientStoredCandidateProgram NLAFFTClientStoredCandidateCalls NLAFFTClientStoredCandidateArguments
variable {q R : ℕ}

structure Output (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (next n width rhsCount a b U V RHS output base overhead ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (candidateProgram K scheme) ticks initial=some final
  pc : final.pc=address K scheme next
  clock : ticks ≤ wholeClock K q R n width rhsCount base+overhead
  words : ∀i : Fin n,∀j : Fin rhsCount,readComplex final.memory output (i.val*rhsCount+j.val)=
    (cauchyMatrix (fun i : Fin n=>readComplex initial.memory a i.val)
      (fun j : Fin n=>readComplex initial.memory b j.val)
      (rawMatrix initial.memory U n width) (rawMatrix initial.memory V width n)*
        rawMatrix initial.memory RHS n rhsCount) i j
  memory : ∀x,x<base → (x<output ∨ output+2*(n*rhsCount) ≤ x) → final.memory x=initial.memory x
  indices : ∀i,51000 ≤ i → final.indices i=initial.indices i
  reals : ∀i,32 ≤ i → final.registers i=initial.registers i

theorem configured_dense_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q)
    (setup b next n width rhsCount a bnode U V RHS output base : ℕ)
    (xs : List Assignment) (hSetup : setup<14) (hb : b<14)
    (hBlockSetup : block K scheme setup=call K scheme setup b (program xs))
    (hBlock : block K scheme b=call K scheme b next (wholeProgram K scheme))
    (hDest : ∀a∈xs,destination a<51000) (state : MachineState) (hp : state.pc=address K scheme setup)
    (hInput : DenseInputs n width rhsCount a bnode U V RHS output base (prepared K scheme setup b xs state))
    (hs : SourcesBefore n width rhsCount a bnode U V RHS output base)
    (hA : Set.InjOn (readComplex state.memory a) (↑(Finset.range n)))
    (hBnodes : Set.InjOn (readComplex state.memory bnode) (↑(Finset.range n)))
    (hApart : ∀i j : Fin n,readComplex state.memory a i.val≠readComplex state.memory bnode j.val) :
    ∃ticks final,Output K scheme next n width rhsCount a bnode U V RHS output base (xs.length+2) ticks state final := by
  let args:=prepared K scheme setup b xs state
  have es : execute (candidateProgram K scheme) (xs.length+1) state=some args :=
    setup_execution K scheme setup b xs hSetup hBlockSetup state hp
  have hm : args.memory=state.memory := prepared_memory K scheme setup b xs state
  have haArgs : Set.InjOn (readComplex args.memory a) (↑(Finset.range n)) := by rw [hm];exact hA
  have hbArgs : Set.InjOn (readComplex args.memory bnode) (↑(Finset.range n)) := by rw [hm];exact hBnodes
  have hapArgs : ∀i j : Fin n,readComplex args.memory a i.val≠readComplex args.memory bnode j.val := by rw [hm];exact hApart
  obtain ⟨ticks,final,hd⟩:=NLAFFTClientStoredCandidateDenseStage.dense_execute K scheme hK hq
    b next n width rhsCount a bnode U V RHS output base hb hBlock args rfl hInput hs haArgs hbArgs hapArgs
  refine ⟨xs.length+1+ticks,final,?_,hd.pc,?_,?_,?_,?_,?_⟩
  · rw [execute_add,es,Option.bind_some]
    exact hd.execution
  · have hc:=hd.clock
    omega
  · simpa only [hm] using hd.words
  · intro x hx hout
    exact (hd.post.memory x hx hout).trans (congrFun hm x)
  · intro i hi
    exact (hd.post.indices i hi).trans (prepared_high K scheme setup b xs state i (by
      intro a ha he
      have hb:=hDest a ha
      omega))
  · intro i hi
    exact (hd.post.reals i hi).trans (congrFun (prepared_reals K scheme setup b xs state) i)

end NLAFFTClientStoredCandidateConfiguredDense
