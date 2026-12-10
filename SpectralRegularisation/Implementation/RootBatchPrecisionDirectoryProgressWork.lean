module

public import SpectralRegularisation.Implementation.RootBatchProcessPrecisionRunWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PrecisionGroups
open NLARootBatch.OccupiedGroups
variable {N : ℕ}

def StoredRun (level : Fin N → ℕ) (dest : ℕ) (g : Fin (groupCount level)) (memory : ℕ → ℝ) : Prop :=
  memory (dest+5*g.val) = (runStart level g : ℝ) ∧
  memory (dest+5*g.val+1) = (groupSize level g : ℝ) ∧
  memory (dest+5*g.val+2) = ((2^(groupLevel level g) : ℕ) : ℝ) ∧
  memory (dest+5*g.val+3) = (height level g : ℝ) ∧
  memory (dest+5*g.val+4) = (groupLevel level g : ℝ)

def StoredRunPrefix (level : Fin N → ℕ) (dest j : ℕ) (memory : ℕ → ℝ) : Prop :=
  ∀ g : Fin (groupCount level), g.val < j → StoredRun level dest g memory

theorem extend_stored_runs (level : Fin N → ℕ) (dest j : ℕ) (inside : j < groupCount level)
    (old new : ℕ → ℝ) (earlierRows : StoredRunPrefix level dest j old)
    (word : StoredRun level dest ⟨j,inside⟩ new)
    (frame : ∀ a, a < dest+5*j ∨ dest+5*j+5 ≤ a → new a = old a) :
    StoredRunPrefix level dest (j+1) new := by
  intro g bound
  by_cases prior : g.val < j
  · obtain ⟨w0,w1,w2,w3,w4⟩ := earlierRows g prior
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact (frame _ (Or.inl (by omega))).trans w0
    · exact (frame _ (Or.inl (by omega))).trans w1
    · exact (frame _ (Or.inl (by omega))).trans w2
    · exact (frame _ (Or.inl (by omega))).trans w3
    · exact (frame _ (Or.inl (by omega))).trans w4
  · have equal : g = ⟨j,inside⟩ := by
      apply Fin.ext
      change g.val = j
      omega
    simpa only [equal] using word

theorem extend_directory_frame (dest j : ℕ) (initial old new : ℕ → ℝ)
    (oldFrame : ∀ a, a < dest ∨ dest+5*j ≤ a → old a = initial a)
    (frame : ∀ a, a < dest+5*j ∨ dest+5*j+5 ≤ a → new a = old a) :
    ∀ a, a < dest ∨ dest+5*(j+1) ≤ a → new a = initial a := by
  intro a outside
  exact (frame a (by omega)).trans (oldFrame a (by omega))

theorem source_fields_from_frame (source dest j : ℕ) (room : source+3*N ≤ dest)
    (initial current : ℕ → ℝ)
    (frame : ∀ a, a < dest ∨ dest+5*j ≤ a → current a = initial a) (i : Fin N) :
    current (source+3*i.val) = initial (source+3*i.val) ∧
      current (source+3*i.val+2) = initial (source+3*i.val+2) := by
  have bound := i.isLt
  exact ⟨frame _ (Or.inl (by omega)),frame _ (Or.inl (by omega))⟩

end NLARootBatch.PrecisionGroups
end
