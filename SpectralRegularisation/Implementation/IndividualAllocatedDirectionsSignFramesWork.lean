module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsParametersWork

@[expose] public section

/-! The actual translated sign run preserves the caller's computed Nat
metadata, protected REAL registers and complete outside-arena memory. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsState
open DeterministicSpectralRegularisation NLAIndividualPhysicalSigns

theorem translated_ray (B cut : ℕ) (before after : ℕ→ℝ)
    (h : ∀ offset,cut ≤ offset → after (B+offset)=before (B+offset)) :
    ∀ address,B+cut ≤ address → after address=before address := by
  intro address ha
  have hB : B ≤ address := by omega
  have he : B+(address-B)=address := Nat.add_sub_of_le hB
  simpa only [he] using h (address-B) (by omega)

theorem sign_workspace_le_end (initial : MachineState) :
    initial.indices 31+scaledOutputBase (initial.indices 0) (initial.indices 0)+2*initial.indices 0 ≤ memoryEnd initial := by
  have hClear:=(arena_layout (initial.indices 0)).1
  unfold memoryEnd arenaLength virtualWeights virtualRight
  omega

theorem Persistent.sign_run {initial current final : MachineState} (h : Persistent initial current)
    (ticks : ℕ) (he : execute translatedProgram ticks current=some final)
    (hBase : final.indices 110900=initial.indices 31)
    (hI : ∀ i,24 ≤ i → i≠110900 → i≠110901 → final.indices i=current.indices i)
    (hLow : ∀ a,a < initial.indices 31 → final.memory a=current.memory a)
    (hRay : ∀ a,initial.indices 31+scaledOutputBase (initial.indices 0) (initial.indices 0)+2*initial.indices 0 ≤ a →
      final.memory a=current.memory a) : Persistent initial final := by
  apply h.transfer
  · intro i hi
    by_cases hEq : i=110900
    · subst i
      exact hBase.trans h.parameters.dimensions.2.1.symm
    · exact hI i (by have hl:=stable_low i hi;omega) hEq (stable_not_compiler_scratch i hi)
  · intro i hi ho
    exact hI i (by omega) (by omega) (by omega)
  · intro a ha
    rcases ha with ha|ha
    · exact hLow a ha
    · exact hRay a ((sign_workspace_le_end initial).trans ha)
  · intro r hr
    apply translated_real_frame ticks current final he r
    unfold ProtectedReal at hr
    rcases hr with hr|hr
    · exact Or.inr hr
    · exact Or.inl hr.1

end NLAIndividualAllocatedDirectionsState
end
