module

/- Attributed actual stored-vector consumer port of StoredCandidateDenseStageWork; original
strict source SHA256 f5800abd7969b8d9deeba7e1356c57bff606cb27a209bc4e8e1ca7de66790c53.
Actual Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateArgumentsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateDenseStage
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientCauchyDenseTailData NLACauchyDenseDomain NLAFFTClientCauchyDenseCanonicalData
open NLAFFTClientStoredCandidateAlgebra NLAFFTClientStoredCandidateProgram NLAFFTClientStoredCandidateCalls
open NLAFFTClientStoredCandidateArguments
variable {q R : ℕ}

structure Output (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (next n width rhsCount a b U V RHS output base ticks : ℕ) (initial final : MachineState) : Prop where
  execution : execute (candidateProgram K scheme) ticks initial=some final
  pc : final.pc=address K scheme next
  clock : ticks ≤ wholeClock K q R n width rhsCount base+1
  post : Post n width rhsCount a b U V RHS output base initial final
  words : ∀i : Fin n,∀j : Fin rhsCount,readComplex final.memory output (i.val*rhsCount+j.val)=
    (cauchyMatrix (fun i : Fin n=>readComplex initial.memory a i.val)
      (fun j : Fin n=>readComplex initial.memory b j.val)
      (rawMatrix initial.memory U n width) (rawMatrix initial.memory V width n)*
        rawMatrix initial.memory RHS n rhsCount) i j

theorem dense_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (b next n width rhsCount a bnode U V RHS output base : ℕ) (hb : b<14)
    (hBlock : block K scheme b=call K scheme b next (wholeProgram K scheme))
    (s : MachineState) (hp : s.pc=address K scheme b)
    (hInput : DenseInputs n width rhsCount a bnode U V RHS output base s)
    (hs : SourcesBefore n width rhsCount a bnode U V RHS output base)
    (hA : Set.InjOn (readComplex s.memory a) (↑(Finset.range n)))
    (hBnodes : Set.InjOn (readComplex s.memory bnode) (↑(Finset.range n)))
    (hApart : ∀i j : Fin n,readComplex s.memory a i.val≠readComplex s.memory bnode j.val) :
    ∃ticks final,Output K scheme next n width rhsCount a bnode U V RHS output base ticks s final := by
  let start : MachineState:={s with pc:=0}
  obtain ⟨ticks,result,he,hh,hc,post,hw⟩:=NLAFFTClientStoredCandidateCauchy.cauchy_product K scheme hK hq
    n width rhsCount a bnode U V RHS output base start rfl hInput.n_eq hInput.width_eq
    hInput.rhsCount_eq hInput.a_eq hInput.b_eq hInput.U_eq hInput.V_eq hInput.rhs_eq
    hInput.output_eq hInput.base_eq hs hA hBnodes hApart
  let final:=callResult K scheme b next result
  have heCall : execute (candidateProgram K scheme) (ticks+1) s=some final :=
    execute_call K scheme b next _ hb hBlock s result hp ticks he hh
  have hPost : Post n width rhsCount a bnode U V RHS output base s final :=
    ⟨post.count,post.width,post.outputBase,post.outputEnd,post.scratchStart,
      post.words,post.memory,post.indices,post.reals⟩
  exact ⟨ticks+1,final,heCall,rfl,Nat.add_le_add_right hc 1,hPost,hw⟩

end NLAFFTClientStoredCandidateDenseStage
