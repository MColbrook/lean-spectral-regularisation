module

public import SpectralRegularisation.Implementation.RootBatchStoredRDescriptorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLARootBatch.Packed

/-- Freeze the R-owned words and arrays after the actual record write. -/
theorem store_resident_r_descriptor (a : MachineState) (pc : a.pc = 0)
    {n b d m floor : ℕ} {mat : Bool → ℕ → ℕ → ℝ} (r : ResidentR a n b d m mat)
    (record : a.indices 133005+21 ≤ floor)
    (fresh : ∀ p, floor ≤ a.indices (nextColumn p) ∧ floor ≤ a.indices (nextBias p)) :
    ∃ f, execute storeResidentRFields 63 a = some f ∧ Halted storeResidentRFields f ∧
      StoredRDescriptor floor (f.indices 31) (a.indices 133005) n b d m
        (fun p => a.indices (nextColumn p)) (fun p => a.indices (nextBias p)) mat f.memory ∧
      (∀ x, (∀ o∈rNaturalFields.map Prod.fst++rRealFields.map Prod.fst,
        x ≠ a.indices 133005+o) → f.memory x = a.memory x) ∧
      (∀ k, 132700 ≤ k → f.indices k = a.indices k) ∧
      (∀ k, 132700 ≤ k → f.registers k = a.registers k) ∧ f.indices 31 = a.indices 31 := by
  obtain ⟨f,go,halt,naturals,reals,resident,old,ix,regs,front⟩ :=
    store_resident_r_fields a pc r (fun p => ⟨record.trans (fresh p).1,record.trans (fresh p).2⟩)
  have natWord (o port : ℕ) (member : (o,port)∈rNaturalFields) :
      f.memory (a.indices 133005+o) = (a.indices port:ℝ) := naturals (o,port) member
  have realWord (o port : ℕ) (member : (o,port)∈rRealFields) :
      f.memory (a.indices 133005+o) = a.registers port := reals (o,port) member
  have stored : StoredRDescriptor floor (f.indices 31) (a.indices 133005) n b d m
      (fun p => a.indices (nextColumn p)) (fun p => a.indices (nextBias p)) mat f.memory := by
    refine ⟨record,fun p => (fresh p).1,fun p => (fresh p).2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      r.positive,r.small,r.budget,r.bounds,?_⟩
    · intro p; rw [front]; exact r.cs p
    · intro p; rw [front]; exact r.bs p
    · exact (natWord 1 132701 (by decide)).trans (congrArg (fun k : ℕ => (k:ℝ)) r.count)
    · exact (natWord 2 132702 (by decide)).trans (congrArg (fun k : ℕ => (k:ℝ)) r.bits)
    · exact (natWord 10 132810 (by decide)).trans (congrArg (fun k : ℕ => (k:ℝ)) r.height)
    · exact natWord 11 132811 (by decide)
    · exact natWord 12 132812 (by decide)
    · exact natWord 13 132813 (by decide)
    · exact natWord 14 132814 (by decide)
    · exact (realWord 15 132730 (by decide)).trans r.mesh
    · exact (realWord 16 132731 (by decide)).trans r.limit
    · exact (realWord 17 132732 (by decide)).trans r.radix
    · exact (realWord 20 132817 (by decide)).trans r.place
    · intro p
      have sameColumn : f.indices (nextColumn p) = a.indices (nextColumn p) := ix _ (by cases p <;> decide)
      have sameBias : f.indices (nextBias p) = a.indices (nextBias p) := ix _ (by cases p <;> decide)
      simpa only [sameColumn,sameBias] using resident.data p
  exact ⟨f,go,halt,stored,old,ix,regs,front⟩

end NLARootBatch.TriangularPreparation
end
