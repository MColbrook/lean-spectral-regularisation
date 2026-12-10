module

/- Attributed actual stored-vector consumer port of StoredCandidateReturnWork; original
strict source SHA256 a9220287f61512390b493c4d4da2f2d14cbe296de35151a0307b6099c0d1ef6a.
Actual Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateReturn
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientStoredCandidateGeometry NLAFFTClientStoredCandidateProgram NLAFFTClientStoredCandidateCalls NLAFFTClientStoredCandidateData
variable {q R : ℕ}

structure Returned (n r s B : ℕ) (state : MachineState) : Prop where
  n_eq : state.indices 0=n
  r_eq : state.indices 1=r
  s_eq : state.indices 2=s
  right_eq : state.indices 15=rightOutput n r s B
  left_eq : state.indices 16=leftOutput n r s B
  scratch_eq : state.indices 17=scratchBase n r s B
  rightEnd_eq : state.indices 18=rightOutput n r s B+2*n*n
  leftEnd_eq : state.indices 19=leftOutput n r s B+2*n*n
  cofactorTranspose_eq : state.indices 20=cofactorTranspose n r s B
  qTranspose_eq : state.indices 21=qTranspose n r s B
  xTranspose_eq : state.indices 22=xTranspose n r s B
  rightProduct_eq : state.indices 23=rightProduct n r s B

theorem return_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (n r s lambda z Q C L SH X W B : ℕ)
    (state : MachineState) (h : Cache n r s lambda z Q C L SH X W B state) :
    Returned n r s B (prepared K scheme 12 13 returnAssignments state) := by
  constructor <;> simp [prepared_index,returnAssignments,run,applyAssignment,value,destination,
    h.n_eq,h.r_eq,h.s_eq,h.lambda_eq,h.z_eq,h.Q_eq,h.C_eq,h.L_eq,h.SH_eq,h.X_eq,h.W_eq,h.B_eq,h.zero_eq,h.spanNN_eq,h.cofactorTranspose_eq,h.qTranspose_eq,h.xTranspose_eq,h.rightProduct_eq,h.rightOutput_eq,h.leftOutput_eq,h.scratchBase_eq]

end NLAFFTClientStoredCandidateReturn
