module

/- Attributed actual stored-vector consumer port of StoredCandidateMetadataWork; original
strict source SHA256 2b02e42469557323581169eb12bcb31bc8d32d61ca49531dac68b0a3bbc40e86.
Actual Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientStoredCandidateGeometry NLAFFTClientStoredCandidateProgram NLAFFTClientStoredCandidateCalls NLAFFTClientStoredCandidateData
variable {q R : ℕ}

theorem inputs_prepared (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (n r s lambda z Q C L SH X W B b next : ℕ)
    (xs : List Assignment) (state : MachineState) (h : Inputs n r s lambda z Q C L SH X W B state)
    (hx : xs=layoutAssignments ∨ xs=qAssignments ∨ xs=xAssignments ∨ xs=rightAssignments ∨ xs=rightTransposeAssignments ∨ xs=leftAssignments ∨ xs=returnAssignments) :
    Inputs n r s lambda z Q C L SH X W B (prepared K scheme b next xs state) := by
  apply inputs_transfer n r s lambda z Q C L SH X W B state _ h
  intro i hi
  apply prepared_high
  intro a ha he
  have hd : ∀a∈xs,destination a∉inputSlots := by
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [layoutAssignments,qAssignments,xAssignments,rightAssignments,rightTransposeAssignments,leftAssignments,returnAssignments,destination,inputSlots]
  exact hd a ha (he ▸ hi)

theorem cache_initialized (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (n r s lambda z Q C L SH X W B : ℕ)
    (state : MachineState) (h : Inputs n r s lambda z Q C L SH X W B state) :
    Cache n r s lambda z Q C L SH X W B (prepared K scheme 0 1 layoutAssignments state) := by
  refine ⟨inputs_prepared K scheme n r s lambda z Q C L SH X W B 0 1 layoutAssignments state h (Or.inl rfl),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [prepared_index,layoutAssignments,run,applyAssignment,value,destination,
      h.n_eq,h.r_eq,h.s_eq,h.lambda_eq,h.z_eq,h.Q_eq,h.C_eq,h.L_eq,h.SH_eq,h.X_eq,h.W_eq,h.B_eq,gap,cofactorTranspose,qTranspose,xTranspose,
      rightProduct,rightOutput,leftOutput,scratchBase,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem cache_prepared (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (n r s lambda z Q C L SH X W B b next : ℕ)
    (xs : List Assignment) (state : MachineState) (h : Cache n r s lambda z Q C L SH X W B state)
    (hx : xs=qAssignments ∨ xs=xAssignments ∨ xs=rightAssignments ∨ xs=rightTransposeAssignments ∨ xs=leftAssignments ∨ xs=returnAssignments) :
    Cache n r s lambda z Q C L SH X W B (prepared K scheme b next xs state) := by
  apply cache_transfer n r s lambda z Q C L SH X W B state _ h
  intro i hi
  apply prepared_high
  intro a ha he
  have hd : ∀a∈xs,destination a∉cachedSlots := by
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [qAssignments,xAssignments,rightAssignments,rightTransposeAssignments,leftAssignments,returnAssignments,destination,cachedSlots,inputSlots]
  exact hd a ha (he ▸ hi)

theorem setting_high (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (xs : List Assignment) (state : MachineState)
    (hx : xs=layoutAssignments ∨ xs=qAssignments ∨ xs=xAssignments ∨ xs=rightAssignments ∨ xs=rightTransposeAssignments ∨ xs=leftAssignments ∨ xs=returnAssignments) (i : ℕ) (hi : 58500 ≤ i) :
    (prepared K scheme b next xs state).indices i=state.indices i := by
  apply prepared_high
  intro a ha he
  have hd : ∀a∈xs,destination a<58500 := by
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [layoutAssignments,qAssignments,xAssignments,rightAssignments,rightTransposeAssignments,leftAssignments,returnAssignments,destination]
  have hda:=hd a ha
  omega

theorem callResult_pc (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (state : MachineState) :
    (callResult K scheme b next state).pc=address K scheme next := rfl

theorem callResult_memory (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (state : MachineState) :
    (callResult K scheme b next state).memory=state.memory := rfl

theorem callResult_indices (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (state : MachineState) :
    (callResult K scheme b next state).indices=state.indices := rfl

theorem callResult_reals (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (state : MachineState) :
    (callResult K scheme b next state).registers=state.registers := rfl

end NLAFFTClientStoredCandidateMetadata
