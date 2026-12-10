module

/- Attributed actual stored-vector consumer port of StoredCandidateCauchyWork; original
strict source SHA256 b9373d3baa775cb34c8b30de7f7daf341ba2623a6475635cfc084bb493fe7e62.
Actual Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseCallerWork
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateAlgebraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateCauchy
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientCauchyDenseExecution NLACauchyDenseDomain NLAFFTClientCauchyDenseTailData
open NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidateAlgebra
variable {q R : ℕ}

theorem cauchy_product (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32≤K) (hq : 2≤q) (n w r a b U V B output base : ℕ) (s : MachineState)
    (hp : s.pc=0) (h0 : s.indices 0=n) (h1 : s.indices 1=w) (h2 : s.indices 2=r)
    (ha : s.indices 15=a) (hb : s.indices 16=b) (hU : s.indices 17=U)
    (hV : s.indices 18=V) (hB : s.indices 19=B) (hout : s.indices 20=output)
    (hbase : s.indices 21=base) (hs : SourcesBefore n w r a b U V B output base)
    (hA : Set.InjOn (readComplex s.memory a) (↑(Finset.range n)))
    (hBnodes : Set.InjOn (readComplex s.memory b) (↑(Finset.range n)))
    (hApart : ∀i j : Fin n,readComplex s.memory a i.val≠readComplex s.memory b j.val) :
    ∃ticks t,execute (wholeProgram K scheme) ticks s=some t ∧ Halted (wholeProgram K scheme) t ∧
      ticks≤wholeClock K q R n w r base ∧ Post n w r a b U V B output base s t ∧
      (∀i : Fin n,∀j : Fin r,readComplex t.memory output (i.val*r+j.val)=
        (cauchyMatrix (fun i : Fin n=>readComplex s.memory a i.val)
          (fun j : Fin n=>readComplex s.memory b j.val)
          (rawMatrix s.memory U n w) (rawMatrix s.memory V w n)*rawMatrix s.memory B n r) i j) := by
  apply wholeProgram_product K scheme hK hq n w r a b U V B output base s hp
    h0 h1 h2 ha hb hU hV hB hout hbase hs hA hBnodes hApart
  exact cauchyMatrix_displacement _ _ _ _ hApart

end NLAFFTClientStoredCandidateCauchy
