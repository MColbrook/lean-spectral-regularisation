module

public import SpectralRegularisation.Implementation.StructuredInverseDFSAssemblyFramesWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSSubtreeModel
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSNodeModel
  NLAStructuredInverseDFSProgram NLAStructuredInverseDFSHalf

/-- A completed actual node execution, stopping at the shared return guard.
The finite arena bound is existential; no maximum-address complexity is claimed. -/
structure SubtreeResult {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (N w base cursor depth level : ℕ) (before after : MachineState) : Prop where
  pc_eq : after.pc=address scheme 3
  left_inverse : readRect after.memory base N N*readRect before.memory base N N=1
  right_inverse : readRect before.memory base N N*readRect after.memory base N N=1
  entry : EntryInputs N w base cursor depth after
  finite_frame : ∃ stop, inputEnd N w base ≤ stop ∧
    ∀ x, (x < base ∨ stop ≤ x) → (x < cursor ∨ cursor+3*level ≤ x) → after.memory x=before.memory x
  indices : ∀ i, 6100 ≤ i → after.indices i=before.indices i
  registers : ∀ i, 10 ≤ i → after.registers i=before.registers i

theorem SubtreeResult.low_frame {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (N w base cursor depth level : ℕ) (before after : MachineState)
    (h : SubtreeResult scheme N w base cursor depth level before after)
    (x : ℕ) (hLow : x < base) (hStack : x < cursor ∨ cursor+3*level ≤ x) :
    after.memory x=before.memory x := by
  obtain ⟨stop,hStop,hm⟩ := h.finite_frame
  exact hm x (Or.inl hLow) hStack

end NLAStructuredInverseDFSSubtreeModel

