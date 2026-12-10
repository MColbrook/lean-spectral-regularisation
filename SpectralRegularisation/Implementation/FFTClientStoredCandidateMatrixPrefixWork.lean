module

/- Attributed actual stored-vector consumer port of StoredCandidateMatrixPrefixWork;
original strict source SHA256
5039efdc0549bb8409ef81f83951e79222e1c0cbb5ad8333b70c49b9bc64ea44. Actual Cauchy calls use
the proved fixed32-capable quotient-FFT backend; internal K is explicit>=32. All runtime
n/r/s, source spans, node injectivities/Away, physical values and original prefix-only
memory/REAL41/Nat58500 frames are retained. Returned scratchStart is not an above-scratch
end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateConfiguredDenseWork
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateConfiguredTransposeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateMatrixPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientCauchyDenseCanonicalData
open NLAFFTClientStoredCandidatePrefix

theorem rawMatrix_prefix (cutoff base rows cols : ℕ) (a b : MachineState)
    (h : Prefix cutoff a b) (hb : base+2*rows*cols ≤ cutoff) :
    rawMatrix b.memory base rows cols=rawMatrix a.memory base rows cols := by
  apply Matrix.ext
  intro i j
  exact complex_prefix cutoff base (rows*cols) a b h (by simpa only [Nat.mul_assoc] using hb)
    (i.val*cols+j.val) (row_index_lt rows cols i.val j.val i.isLt j.isLt)

theorem nodeVector_prefix (cutoff base count : ℕ) (a b : MachineState)
    (h : Prefix cutoff a b) (hb : base+2*count ≤ cutoff) :
    (fun i : Fin count=>readComplex b.memory base i.val)=
      (fun i : Fin count=>readComplex a.memory base i.val) := by
  funext i
  exact complex_prefix cutoff base count a b h hb i.val i.isLt

end NLAFFTClientStoredCandidateMatrixPrefix
