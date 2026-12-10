module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedCofactorRowWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentParameterFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation

def numeratorPort (k : ℕ) : Prop := k∈[31,114003,114352,120002,120003,120004,132702,133005,133020,133021,133022,133023,133024,178100,178101,180013,181210,181211,181212,181213,181214] ∨ 181218≤k

theorem sorted_numerator_ports {left : Bool} {a f : MachineState} {t : ℕ}
    (run : execute (sortedNumeratorRow left) t a=some f) :
    ∀ k, numeratorPort k → f.indices k=a.indices k := by
  intro k permit
  rcases permit with small|high
  · have keep : programKeepsIndex (sortedNumeratorRow left) k := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at small
      rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases left <;> unfold programKeepsIndex <;> decide +kernel
    exact execute_keeps_index _ _ _ _ _ keep run
  · have below : programIndexWritesBelow (sortedNumeratorRow left) 181218 := by
      cases left <;> unfold programIndexWritesBelow <;> decide +kernel
    exact execute_keeps_large_indices _ _ _ _ _ below run k high
end NLARootBatch.ReferenceTransport
end
