module

public import SpectralRegularisation.Implementation.VectorSquaredSumDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorSquaredSumInvariant
open DeterministicSpectralRegularisation NLAVectorSquaredSumProgram NLAVectorSquaredSumData

theorem initial_invariant (count source stride : ℕ) (s : MachineState)
    (h : Inputs count source stride s) : Invariant count source stride 0 s (initialState s) := by
  refine ⟨?_,rfl,?_,?_,?_,?_,?_,rfl,?_,?_⟩
  · constructor <;> simp [initialState,h.count_eq,h.source_eq,h.stride_eq]
  · simp [initialState]
  · simp [initialState]
  · simp [initialState,h.stride_eq]
  · simp [initialState,h.source_eq]
  · simp [initialState,value]
  · intro i hi
    have h0 : i≠59100 := by omega
    have h1 : i≠59101 := by omega
    have h2 : i≠59102 := by omega
    have h3 : i≠59103 := by omega
    have h4 : i≠59104 := by omega
    simp [initialState,h0,h1,h2,h3,h4]
  · intro i hi
    have h0 : i≠64 := by omega
    simp [initialState,h0]

theorem iteration_invariant (count source stride j : ℕ) (initial state : MachineState)
    (h : Invariant count source stride j initial state) :
    Invariant count source stride (j+1) initial (iterationState state) := by
  refine ⟨?_,rfl,?_,?_,?_,?_,?_,h.memory,?_,?_⟩
  · constructor <;> simp [iterationState,h.count_eq,h.source_eq,h.stride_eq]
  · simp [iterationState,h.counter]
  · simp [iterationState,h.one]
  · simp [iterationState,h.step]
  · simp [iterationState,h.address,h.step]
    ring
  · simp [iterationState,h.sum,h.address,h.memory,value_succ,pow_two,add_assoc]
  · intro i hi
    have h0 : i≠59100 := by omega
    have h1 : i≠59101 := by omega
    have h5 : i≠59105 := by omega
    simpa [iterationState,h0,h1,h5] using h.indices i hi
  · intro i hi
    have h0 : i≠64 := by omega
    have h1 : i≠65 := by omega
    have h2 : i≠66 := by omega
    simpa [iterationState,h0,h1,h2] using h.reals i hi

end NLAVectorSquaredSumInvariant
