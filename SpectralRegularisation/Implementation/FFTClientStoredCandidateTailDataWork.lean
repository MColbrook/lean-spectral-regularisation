module

/- Attributed actual stored-vector consumer port of StoredCandidateTailDataWork; original
strict source SHA256 ce321c78240cadec8f8c3e7001188d644d8ce36a18afb3bd9e9ee94c8989ea11.
Actual Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateMatrixPrefixWork
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateReturnWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateTailData
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientCauchyDenseCanonicalData NLAFFTClientCauchyDenseTailData
open NLAFFTClientStoredCandidateAlgebra NLAFFTClientStoredCandidateGeometry NLAFFTClientStoredCandidateProgram NLAFFTClientStoredCandidateReturn
variable {q R : ℕ}

def rightValue (n r s lambda z B : ℕ) (memory : ℕ→ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (cauchyMatrix (fun i : Fin n=>readComplex memory z i.val)
    (fun j : Fin n=>readComplex memory lambda j.val)
    (rawMatrix memory (cofactorTranspose n r s B) n r)
    (rawMatrix memory (qTranspose n r s B) r n)*rawMatrix memory (xTranspose n r s B) n n).transpose

def leftValue (n s lambda z L SH W : ℕ) (memory : ℕ→ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  cauchyMatrix (fun i : Fin n=>readComplex memory z i.val)
    (fun j : Fin n=>readComplex memory lambda j.val)
    (rawMatrix memory L n s) (rawMatrix memory SH s n)*rawMatrix memory W n n

structure Output (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (n r s lambda z L SH W B ticks : ℕ) (initial final : MachineState) : Prop where
  execution : execute (candidateProgram K scheme) ticks initial=some final
  pc : final.pc=address K scheme 13
  clock : ticks ≤ wholeClock K q R n r n (scratchBase n r s B)+
    wholeClock K q R n s n (scratchBase n r s B)+NLAOrdinaryRectangularTransposeProgram.transposeClock n n+100
  returned : Returned n r s B final
  rightWords : ∀i j : Fin n,readComplex final.memory (rightOutput n r s B) (i.val*n+j.val)=
    rightValue n r s lambda z B initial.memory i j
  leftWords : ∀i j : Fin n,readComplex final.memory (leftOutput n r s B) (i.val*n+j.val)=
    leftValue n s lambda z L SH W initial.memory i j
  memory : ∀x,x<scratchBase n r s B → (x<B ∨ leftOutput n r s B+2*n*n ≤ x) → final.memory x=initial.memory x
  indices : ∀i,58500 ≤ i → final.indices i=initial.indices i
  reals : ∀i,41 ≤ i → final.registers i=initial.registers i

end NLAFFTClientStoredCandidateTailData
