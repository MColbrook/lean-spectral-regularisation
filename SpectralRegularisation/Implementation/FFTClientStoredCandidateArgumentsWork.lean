module

/- Attributed actual stored-vector consumer port of StoredCandidateArgumentsWork; original
strict source SHA256 c1cb2379484a88845c06f9e6b2111f6e5cd3601075e047140b1afa01f1699388.
Actual Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientStoredCandidateGeometry NLAFFTClientStoredCandidateProgram NLAFFTClientStoredCandidateCalls NLAFFTClientStoredCandidateData
variable {q R : ℕ}

theorem cofactor_arguments (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (n r s lambda z Q C L SH X W B : ℕ)
    (state : MachineState) (h : Inputs n r s lambda z Q C L SH X W B state) :
    NLAOrdinaryRectangularTransposeData.Inputs r n C (cofactorTranspose n r s B)
      (prepared K scheme 0 1 layoutAssignments state) := by
  constructor <;> simp [prepared_index,layoutAssignments,run,applyAssignment,value,destination,
    h.n_eq,h.r_eq,h.s_eq,h.lambda_eq,h.z_eq,h.Q_eq,h.C_eq,h.L_eq,h.SH_eq,h.X_eq,h.W_eq,h.B_eq,gap,cofactorTranspose,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem q_arguments (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (n r s lambda z Q C L SH X W B : ℕ)
    (state : MachineState) (h : Cache n r s lambda z Q C L SH X W B state) :
    NLAOrdinaryRectangularTransposeData.Inputs n r (Q) (qTranspose n r s B)
      (prepared K scheme 2 3 qAssignments state) := by
  constructor <;> simp [prepared_index,qAssignments,run,applyAssignment,value,destination,
    h.n_eq,h.r_eq,h.s_eq,h.lambda_eq,h.z_eq,h.Q_eq,h.C_eq,h.L_eq,h.SH_eq,h.X_eq,h.W_eq,h.B_eq,h.zero_eq,h.spanNN_eq,h.cofactorTranspose_eq,h.qTranspose_eq,h.xTranspose_eq,h.rightProduct_eq,h.rightOutput_eq,h.leftOutput_eq,h.scratchBase_eq]

theorem x_arguments (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (n r s lambda z Q C L SH X W B : ℕ)
    (state : MachineState) (h : Cache n r s lambda z Q C L SH X W B state) :
    NLAOrdinaryRectangularTransposeData.Inputs n n (X) (xTranspose n r s B)
      (prepared K scheme 4 5 xAssignments state) := by
  constructor <;> simp [prepared_index,xAssignments,run,applyAssignment,value,destination,
    h.n_eq,h.r_eq,h.s_eq,h.lambda_eq,h.z_eq,h.Q_eq,h.C_eq,h.L_eq,h.SH_eq,h.X_eq,h.W_eq,h.B_eq,h.zero_eq,h.spanNN_eq,h.cofactorTranspose_eq,h.qTranspose_eq,h.xTranspose_eq,h.rightProduct_eq,h.rightOutput_eq,h.leftOutput_eq,h.scratchBase_eq]

theorem rightTranspose_arguments (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (n r s lambda z Q C L SH X W B : ℕ)
    (state : MachineState) (h : Cache n r s lambda z Q C L SH X W B state) :
    NLAOrdinaryRectangularTransposeData.Inputs n n (rightProduct n r s B) (rightOutput n r s B)
      (prepared K scheme 8 9 rightTransposeAssignments state) := by
  constructor <;> simp [prepared_index,rightTransposeAssignments,run,applyAssignment,value,destination,
    h.n_eq,h.r_eq,h.s_eq,h.lambda_eq,h.z_eq,h.Q_eq,h.C_eq,h.L_eq,h.SH_eq,h.X_eq,h.W_eq,h.B_eq,h.zero_eq,h.spanNN_eq,h.cofactorTranspose_eq,h.qTranspose_eq,h.xTranspose_eq,h.rightProduct_eq,h.rightOutput_eq,h.leftOutput_eq,h.scratchBase_eq]

structure DenseInputs (n w r a b U V RHS output base : ℕ) (state : MachineState) : Prop where
  n_eq : state.indices 0=n
  width_eq : state.indices 1=w
  rhsCount_eq : state.indices 2=r
  a_eq : state.indices 15=a
  b_eq : state.indices 16=b
  U_eq : state.indices 17=U
  V_eq : state.indices 18=V
  rhs_eq : state.indices 19=RHS
  output_eq : state.indices 20=output
  base_eq : state.indices 21=base

theorem right_arguments (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (n r s lambda z Q C L SH X W B : ℕ)
    (state : MachineState) (h : Cache n r s lambda z Q C L SH X W B state) :
    DenseInputs n r n z lambda (cofactorTranspose n r s B) (qTranspose n r s B) (xTranspose n r s B) (rightProduct n r s B) (scratchBase n r s B)
      (prepared K scheme 6 7 rightAssignments state) := by
  constructor <;> simp [prepared_index,rightAssignments,run,applyAssignment,value,destination,
    h.n_eq,h.r_eq,h.s_eq,h.lambda_eq,h.z_eq,h.Q_eq,h.C_eq,h.L_eq,h.SH_eq,h.X_eq,h.W_eq,h.B_eq,h.zero_eq,h.spanNN_eq,h.cofactorTranspose_eq,h.qTranspose_eq,h.xTranspose_eq,h.rightProduct_eq,h.rightOutput_eq,h.leftOutput_eq,h.scratchBase_eq]

theorem left_arguments (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (n r s lambda z Q C L SH X W B : ℕ)
    (state : MachineState) (h : Cache n r s lambda z Q C L SH X W B state) :
    DenseInputs n s n z lambda (L) (SH) (W) (leftOutput n r s B) (scratchBase n r s B)
      (prepared K scheme 10 11 leftAssignments state) := by
  constructor <;> simp [prepared_index,leftAssignments,run,applyAssignment,value,destination,
    h.n_eq,h.r_eq,h.s_eq,h.lambda_eq,h.z_eq,h.Q_eq,h.C_eq,h.L_eq,h.SH_eq,h.X_eq,h.W_eq,h.B_eq,h.zero_eq,h.spanNN_eq,h.cofactorTranspose_eq,h.qTranspose_eq,h.xTranspose_eq,h.rightProduct_eq,h.rightOutput_eq,h.leftOutput_eq,h.scratchBase_eq]

end NLAFFTClientStoredCandidateArguments
