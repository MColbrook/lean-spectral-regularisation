module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsBasesWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsWordFramesWork

@[expose] public section

/-! Compact span and prefix laws for the six computed vector buffers. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsState
open DeterministicSpectralRegularisation

theorem vector_base_ge (initial : MachineState) (offset : ℕ) :
    initial.indices 31 ≤ vectorBase initial offset := by unfold vectorBase ytBase;omega

theorem vector_base_mono (initial : MachineState) {i j : ℕ} (hij : i ≤ j) :
    vectorBase initial i ≤ vectorBase initial j := by
  have h1:=Nat.mul_le_mul_left 2 hij
  have h2:=Nat.mul_le_mul_right (initial.indices 0) h1
  unfold vectorBase
  omega

theorem vector_end_before (initial : MachineState) {i j : ℕ} (hij : i+1 ≤ j) :
    vectorBase initial i+2*initial.indices 0 ≤ vectorBase initial j := by
  rw [vector_base_next]
  exact vector_base_mono initial hij

theorem yt_before_vector (initial : MachineState) (offset : ℕ) :
    ytBase initial+2*(initial.indices 0*initial.indices 0) ≤ vectorBase initial offset :=
  (yt_vector_start initial).le.trans (vector_base_mono initial (Nat.zero_le offset))

theorem xt_before_vector (initial : MachineState) (offset : ℕ) :
    xtBase initial+2*(initial.indices 0*initial.indices 0) ≤ vectorBase initial offset := by
  have h1:=xt_before_yt initial
  have h2:=yt_before_vector initial offset
  omega

theorem vector_memory_end (initial : MachineState) : vectorBase initial 6=memoryEnd initial := by
  unfold vectorBase ytBase memoryEnd
  ring

theorem vector_fresh_span (initial : MachineState) (offset : Fin 6) :
    initial.indices 31 ≤ vectorBase initial offset.val ∧
      vectorBase initial offset.val+2*initial.indices 0 ≤ memoryEnd initial := by
  refine ⟨vector_base_ge initial offset.val,?_⟩
  rw [←vector_memory_end]
  exact vector_end_before initial (by have hi:=offset.isLt;omega)

theorem prefix_of_output (cut output count : ℕ) (before after : ℕ→ℝ) (hCut : cut ≤ output)
    (hM : ∀ a,a < output ∨ output+count ≤ a → after a=before a) :
    ∀ a,a < cut → after a=before a := by
  intro a ha
  exact hM a (Or.inl (by omega))

theorem prefix_forward (cut output count : ℕ) (original before after : ℕ→ℝ) (hCut : cut ≤ output)
    (hPrefix : ∀ a,a < cut → before a=original a)
    (hM : ∀ a,a < output ∨ output+count ≤ a → after a=before a) :
    ∀ a,a < cut → after a=original a := by
  intro a ha
  exact (hM a (Or.inl (by omega))).trans (hPrefix a ha)

end NLAIndividualAllocatedDirectionsState
end
