module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairMetadataWork; original source SHA256
9ce1e5cc3faffbd1f3b4008850b00bad525fe3bc1bf2f8fb06e8ceede91e31ca. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientResolventCofactorPairGeometry NLAFFTClientResolventCofactorPairProgram
open NLAFFTClientResolventCofactorPairCalls NLAFFTClientResolventCofactorPairData

theorem inputs_prepared (radix n r s lambda Q F S queries count B b next : ℕ)
    (xs : List Assignment) (state : MachineState) (h : Inputs n r s lambda Q F S queries count B state)
    (hx : xs=adjointAssignments ∨ xs=rightAssignments ∨ xs=leftAssignments ∨ xs=returnAssignments) :
    Inputs n r s lambda Q F S queries count B (prepared radix b next xs state) := by
  apply inputs_transfer n r s lambda Q F S queries count B state _ h
  intro i hi
  apply prepared_high
  intro a ha he
  have hd : ∀a∈xs,destination a∉inputSlots := by
    rcases hx with rfl|rfl|rfl|rfl <;>
      simp [adjointAssignments,rightAssignments,leftAssignments,returnAssignments,destination,inputSlots]
  exact hd a ha (he ▸ hi)

theorem cache_initialized (radix n r s lambda Q F S queries count B : ℕ)
    (state : MachineState) (h : Inputs n r s lambda Q F S queries count B state) :
    Cache n r s lambda Q F S queries count B (prepared radix 0 1 adjointAssignments state) := by
  refine ⟨inputs_prepared radix n r s lambda Q F S queries count B 0 1 adjointAssignments state h (Or.inl rfl),?_,?_⟩
  · simp [prepared_index,adjointAssignments,run,applyAssignment,value,destination]
  · simp [prepared_index,adjointAssignments,run,applyAssignment,value,destination,
      h.n_eq,h.s_eq,h.S_eq,h.B_eq,adjointEnd_eq,pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem adjoint_arguments (radix n r s lambda Q F S queries count B : ℕ)
    (state : MachineState) (h : Inputs n r s lambda Q F S queries count B state) :
    NLARectangularConjugateTranspose.Inputs n s S B (prepared radix 0 1 adjointAssignments state) := by
  constructor <;> simp [prepared_index,adjointAssignments,run,applyAssignment,value,destination,
    h.n_eq,h.s_eq,h.S_eq,h.B_eq]

theorem cache_prepared (radix n r s lambda Q F S queries count B b next : ℕ)
    (xs : List Assignment) (state : MachineState) (h : Cache n r s lambda Q F S queries count B state)
    (hx : xs=rightAssignments ∨ xs=leftAssignments ∨ xs=returnAssignments) :
    Cache n r s lambda Q F S queries count B (prepared radix b next xs state) := by
  apply cache_transfer n r s lambda Q F S queries count B state _ h
  intro i hi
  apply prepared_high
  intro a ha he
  have hd : ∀a∈xs,destination a∉cachedSlots := by
    rcases hx with rfl|rfl|rfl <;>
      simp [rightAssignments,leftAssignments,returnAssignments,destination,cachedSlots,inputSlots]
  exact hd a ha (he ▸ hi)

theorem setting_high (radix b next : ℕ) (xs : List Assignment) (state : MachineState)
    (hx : xs=adjointAssignments ∨ xs=rightAssignments ∨ xs=leftAssignments ∨ xs=returnAssignments)
    (i : ℕ) (hi : 57600 ≤ i) :
    (prepared radix b next xs state).indices i=state.indices i := by
  apply prepared_high
  intro a ha he
  have hd : ∀a∈xs,destination a<57600 := by
    rcases hx with rfl|rfl|rfl|rfl <;>
      simp [adjointAssignments,rightAssignments,leftAssignments,returnAssignments,destination]
  have hda:=hd a ha
  omega

theorem prepared_pc (radix b next : ℕ) (xs : List Assignment) (state : MachineState) :
    (prepared radix b next xs state).pc=address radix next := rfl

theorem callResult_pc (radix b next : ℕ) (state : MachineState) :
    (callResult radix b next state).pc=address radix next := rfl

theorem callResult_memory (radix b next : ℕ) (state : MachineState) :
    (callResult radix b next state).memory=state.memory := rfl

theorem callResult_indices (radix b next : ℕ) (state : MachineState) :
    (callResult radix b next state).indices=state.indices := rfl

theorem callResult_reals (radix b next : ℕ) (state : MachineState) :
    (callResult radix b next state).registers=state.registers := rfl

end NLAFFTClientResolventCofactorPairMetadata
