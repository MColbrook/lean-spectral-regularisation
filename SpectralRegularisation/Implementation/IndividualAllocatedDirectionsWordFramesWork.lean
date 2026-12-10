module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsParametersWork
public import SpectralRegularisation.Implementation.SeedEigenvectorDirectMeaningWork

@[expose] public section

/-! Attributed ordinary-memory frame bridges. Existing complex-prefix and
matrix-prefix proofs are reused with zero repeated proof credit. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsState
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAMatrixMemoryRefinement
  NLAComplexSelectionMemory NLAIndividualMatrixVector

theorem vector_prefix (n base frontier : ℕ) (before after : ℕ→ℝ)
    (hSpan : base+2*n ≤ frontier) (hMemory : ∀ a,a < frontier → after a=before a) :
    readVector n after base=readVector n before base := by
  funext i
  have h:=word_eq_of_prefix before after base n (fun a ha=>hMemory a (by omega)) i.val i.isLt
  simpa only [readVector,readComplex,word] using h

theorem vector_after (n base frontier : ℕ) (before after : ℕ→ℝ)
    (hSpan : frontier ≤ base) (hMemory : ∀ a,frontier ≤ a → after a=before a) :
    readVector n after base=readVector n before base := by
  funext i
  apply Complex.ext
  · exact hMemory _ (by omega)
  · exact hMemory _ (by omega)

theorem matrix_prefix (n base frontier : ℕ) (before after : ℕ→ℝ)
    (hSpan : base+2*(n*n) ≤ frontier) (hMemory : ∀ a,a < frontier → after a=before a) :
    readMatrix after base n=readMatrix before base n :=
  NLASeedEigenvectorDirectMeaning.matrix_prefix n base frontier before after hSpan hMemory

theorem real_block_prefix (count base frontier : ℕ) (before after : ℕ→ℝ)
    (hSpan : base+count ≤ frontier) (hMemory : ∀ a,a < frontier → after a=before a)
    (j : ℕ) (hj : j < count) : after (base+j)=before (base+j) :=
  hMemory _ (by omega)

theorem Persistent.input_matrix {initial current : MachineState} (h : Persistent initial current)
    (slot : ℕ) (hSlot : slot∈[110001,110002,110003])
    (hSpan : initial.indices slot+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    readMatrix current.memory (current.indices slot) (initial.indices 0)=
      readMatrix initial.memory (initial.indices slot) (initial.indices 0) := by
  rw [h.parameters.input slot hSlot]
  exact matrix_prefix _ _ _ _ _ hSpan (fun a ha=>h.memory a (Or.inl ha))

theorem Persistent.input_weight {initial current : MachineState} (h : Persistent initial current)
    (hSpan : initial.indices 110003+initial.indices 0 ≤ initial.indices 31)
    (i : Fin (initial.indices 0)) :
    current.memory (current.indices 110003+i.val)=initial.memory (initial.indices 110003+i.val) := by
  rw [h.parameters.input 110003 (by simp)]
  exact h.memory _ (Or.inl (by omega))

end NLAIndividualAllocatedDirectionsState
end
