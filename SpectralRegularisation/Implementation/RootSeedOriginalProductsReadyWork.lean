module

public import SpectralRegularisation.Implementation.RootSeedOriginalProductsStateWork
public import SpectralRegularisation.Implementation.RootSeedOriginalProductCallWork

@[expose] public section

/-! Opaque stage invariant for the six actual products. This records the
fixed cache/allocation and memory frame and composes them across each call. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedOriginalProductsReady
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLARootSeedOriginalProductsProgram
  NLARootSeedOriginalProductsState NLARootSeedOriginalProductCall

structure Ready (initial current : MachineState) : Prop where
  cache : Cache initial current
  storage : Storage (initial.indices 0) (initial.indices 31) current
  high_indices : ∀ i,47200 ≤ i → i < 102000 ∨ 103000 ≤ i → current.indices i=initial.indices i
  memory : ∀ x,x < initial.indices 31 ∨
    initial.indices 31+12*(initial.indices 0*initial.indices 0) ≤ x → current.memory x=initial.memory x
  reals : ∀ i,8 ≤ i → current.registers i=initial.registers i

theorem Ready.count {initial current : MachineState} (h : Ready initial current) :
    current.indices 102000=initial.indices 0 := h.cache.values 0 (by decide)

theorem Ready.right_pointer {initial current : MachineState} (h : Ready initial current) :
    current.indices 102018=initial.indices 18 := h.cache.values 18 (by decide)

theorem Ready.left_pointer {initial current : MachineState} (h : Ready initial current) :
    current.indices 102017=initial.indices 17 := h.cache.values 17 (by decide)

theorem setup_ready (initial : MachineState) :
    ∃ final,ChainExecution [program saveAssignments,program storageAssignments] initial 36 final ∧
      Ready initial final := by
  obtain ⟨final,he,hCache,hStorage,hIndices,hm,hr⟩ := setup_execution initial
  exact ⟨final,he,hCache,hStorage,hIndices,fun x _ => congrFun hm x,fun i _ => congrFun hr i⟩

theorem Ready.original_matrix {initial current : MachineState} (h : Ready initial current)
    (pointer : ℕ) (hSpan : pointer+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    readMatrix current.memory pointer (initial.indices 0)=readMatrix initial.memory pointer (initial.indices 0) :=
  matrix_prefix _ _ _ _ _ hSpan (fun x hx => h.memory x (Or.inl hx))

theorem Ready.product_step {initial current : MachineState} (h : Ready initial current)
    (left right output : ℕ) (hLeftReg : 47200 ≤ left) (hRightReg : 47200 ≤ right) (hOutputReg : 47200 ≤ output)
    (hLeft : current.indices left+2*(initial.indices 0*initial.indices 0) ≤ current.indices output)
    (hRight : current.indices right+2*(initial.indices 0*initial.indices 0) ≤ current.indices output)
    (hLow : initial.indices 31 ≤ current.indices output)
    (hUp : current.indices output+2*(initial.indices 0*initial.indices 0) ≤
      initial.indices 31+12*(initial.indices 0*initial.indices 0)) :
    ∃ ticks final,ChainExecution (productSources left right output) current ticks final ∧
      ticks ≤ 60*(initial.indices 0+1)^3 ∧ Ready initial final ∧
      readMatrix final.memory (current.indices output) (initial.indices 0)=
        readMatrix current.memory (current.indices left) (initial.indices 0)*
          readMatrix current.memory (current.indices right) (initial.indices 0) ∧
      (∀ x,x < current.indices output ∨ current.indices output+2*(initial.indices 0*initial.indices 0) ≤ x →
        final.memory x=current.memory x) := by
  obtain ⟨ticks,final,he,hClock,hProduct,hMemory,hIndices,hReals⟩ :=
    NLARootSeedOriginalProductCall.product_step left right output current hLeftReg hRightReg hOutputReg h.cache.zero
      (by rw [h.count];exact hLeft) (by rw [h.count];exact hRight)
  rw [h.count] at hClock hProduct hMemory
  have hHigh : ∀ i,102000 ≤ i → final.indices i=current.indices i := fun i hi => hIndices i (by omega)
  refine ⟨ticks,final,he,hClock,⟨h.cache.transfer hHigh,h.storage.transfer hHigh,?_,?_,?_⟩,hProduct,hMemory⟩
  · intro i hi hout
    exact (hIndices i hi).trans (h.high_indices i hi hout)
  · intro x hx
    have ha : x < current.indices output ∨ current.indices output+2*(initial.indices 0*initial.indices 0) ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl (lt_of_lt_of_le hx hLow)
      · exact Or.inr (le_trans hUp hx)
    exact (hMemory x ha).trans (h.memory x hx)
  · intro i hi
    exact (hReals i hi).trans (h.reals i hi)

end NLARootSeedOriginalProductsReady
end
