module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentCacheWork

@[expose] public section

/-! Literal setters create the conjugation and two ordinary product
ABIs. All raw row pointers are computed from the original cached data. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentRowSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationMixedMomentProgram NLALocalIterationMixedMomentExecutionData
open NLALocalIterationMixedMomentCache

theorem conjugate_values {n m C G B t : ℕ} {s : MachineState} (h : RowInputs n m C G B t s) :
    RowInputs n m C G B t (run conjugateAssignments s) ∧
      NLALocalIterationMixedMomentConjugateData.Cache m (C+2*m*t) (conjugateBase n B) (run conjugateAssignments s) ∧
      (run conjugateAssignments s).indices 116070=0 ∧
      (run conjugateAssignments s).indices 116063=G+2*(m*m)*t ∧
      (run conjugateAssignments s).indices 116064=B+2*t := by
  refine ⟨NLALocalIterationMixedMomentCache.RowInputs.transfer h
    (assignment_protected _ (Or.inl rfl) _),?_,?_,?_,?_⟩
  · constructor <;> simp [conjugateAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value,
      h.targets,h.features,h.coefficients,h.moments,h.frontier,h.conjugate,h.counter,h.square,h.zero,h.one,h.two,
      Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  all_goals simp [conjugateAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value,
    h.targets,h.features,h.coefficients,h.moments,h.frontier,h.conjugate,h.counter,h.square,h.zero,h.one,h.two,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem product_values {n m C G B t : ℕ} {s : MachineState} (h : RowInputs n m C G B t s)
    (hC : s.indices 116061=C+2*m*t) (hG : s.indices 116063=G+2*(m*m)*t) :
    RowInputs n m C G B t (run productAssignments s) ∧
      (run productAssignments s).indices 47014=m ∧ (run productAssignments s).indices 47000=m ∧
      (run productAssignments s).indices 47001=1 ∧
      (run productAssignments s).indices 47002=G+2*(m*m)*t ∧
      (run productAssignments s).indices 47003=C+2*m*t ∧
      (run productAssignments s).indices 47004=productBase n m B := by
  refine ⟨NLALocalIterationMixedMomentCache.RowInputs.transfer h
    (assignment_protected _ (Or.inr (Or.inl rfl)) _),?_⟩
  simp [productAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value,h.features,h.product,h.zero,hC,hG]

theorem pairing_values {n m C G B t : ℕ} {s : MachineState} (h : RowInputs n m C G B t s) :
    RowInputs n m C G B t (run pairingAssignments s) ∧
      (run pairingAssignments s).indices 47014=1 ∧ (run pairingAssignments s).indices 47000=m ∧
      (run pairingAssignments s).indices 47001=1 ∧
      (run pairingAssignments s).indices 47002=conjugateBase n B ∧
      (run pairingAssignments s).indices 47003=productBase n m B ∧
      (run pairingAssignments s).indices 47004=pairingBase n m B := by
  refine ⟨NLALocalIterationMixedMomentCache.RowInputs.transfer h
    (assignment_protected _ (Or.inr (Or.inr rfl)) _),?_⟩
  simp [pairingAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value,
    h.features,h.conjugate,h.product,h.pairing,h.zero]

theorem product_high (args : List Assignment) (ha : args=productAssignments ∨ args=pairingAssignments)
    (s : MachineState) (i : ℕ) (hi : 47200 ≤ i) : (run args s).indices i=s.indices i := by
  apply run_index_outside
  rcases ha with rfl|rfl <;> simp [productAssignments,pairingAssignments,destination] <;> omega

end NLALocalIterationMixedMomentRowSetup
end
