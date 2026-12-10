module

/- Attributed actual stored-vector consumer port of StoredCandidateRootDataWork; original
strict source SHA256 34268e679e995480c9f8ac08609fcf174ff69c066188f8017af6b1e0b8ea89a3.
Actual Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateMeaningWork
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateTailWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateRootData
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientCauchyDenseCanonicalData
open NLAFFTClientStoredCandidateAlgebra NLAFFTClientStoredCandidateGeometry NLAFFTClientStoredCandidateProgram NLAFFTClientStoredCandidateReturn
variable {q R : ℕ}

structure Output (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (n r s lambda z Q C L SH X W B ticks : ℕ) (initial final : MachineState) : Prop where
  execution : execute (candidateProgram K scheme) ticks initial=some final
  halted : Halted (candidateProgram K scheme) final
  pc : final.pc=address K scheme 13
  clock : ticks ≤ NLAFFTClientStoredCandidateProgram.clock K q R n r s B
  returned : Returned n r s B final
  rightWords : ∀i j : Fin n,readComplex final.memory (rightOutput n r s B) (i.val*n+j.val)=
    rightCandidate (fun i : Fin n=>readComplex initial.memory lambda i.val)
      (fun i : Fin n=>readComplex initial.memory z i.val)
      (rawMatrix initial.memory Q n r) (rawMatrix initial.memory C r n) (rawMatrix initial.memory X n n) i j
  leftWords : ∀i j : Fin n,readComplex final.memory (leftOutput n r s B) (i.val*n+j.val)=
    leftCandidate (fun i : Fin n=>readComplex initial.memory lambda i.val)
      (fun i : Fin n=>readComplex initial.memory z i.val)
      (rawMatrix initial.memory L n s) (rawMatrix initial.memory SH s n) (rawMatrix initial.memory W n n) i j
  memory : ∀x,x<scratchBase n r s B → (x<B ∨ leftOutput n r s B+2*n*n ≤ x) → final.memory x=initial.memory x
  indices : ∀i,58500 ≤ i → final.indices i=initial.indices i
  reals : ∀i,41 ≤ i → final.registers i=initial.registers i

end NLAFFTClientStoredCandidateRootData
