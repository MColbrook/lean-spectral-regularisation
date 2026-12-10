module

public import SpectralRegularisation.Implementation.RootBatchPreparedResidentRWork
public import SpectralRegularisation.Implementation.RootBatchDirectoryStoreRealWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed

def rNaturalFields : List (ℕ×ℕ) := [(1,132701),(2,132702),(10,132810),
  (11,132811),(12,132812),(13,132813),(14,132814)]
def rRealFields : List (ℕ×ℕ) := [(15,132730),(16,132731),(17,132732),(20,132817)]
def storeResidentRFields := sequenceProgram (storeNatFields rNaturalFields) (storeRealFields rRealFields)

/-- Write only the R-owned fields of the existing 21-word descriptor. The
reserved record precedes the newly packed arrays, whose contents survive. -/
theorem store_resident_r_fields (a : MachineState) (pc : a.pc = 0)
    {n b d m : ℕ} {mat : Bool → ℕ → ℕ → ℝ} (r : ResidentR a n b d m mat)
    (away : ∀ p, a.indices 133005+21 ≤ a.indices (nextColumn p) ∧
      a.indices 133005+21 ≤ a.indices (nextBias p)) :
    ∃ f, execute storeResidentRFields 63 a = some f ∧ Halted storeResidentRFields f ∧
      (∀ x∈rNaturalFields, f.memory (a.indices 133005+x.1) = (a.indices x.2:ℝ)) ∧
      (∀ x∈rRealFields, f.memory (a.indices 133005+x.1) = a.registers x.2) ∧
      ResidentR f n b d m mat ∧
      (∀ x, (∀ o∈rNaturalFields.map Prod.fst++rRealFields.map Prod.fst,
        x ≠ a.indices 133005+o) → f.memory x = a.memory x) ∧
      (∀ k, 132700 ≤ k → f.indices k = a.indices k) ∧
      (∀ k, 132700 ≤ k → f.registers k = a.registers k) ∧ f.indices 31 = a.indices 31 := by
  obtain ⟨g,natRun,natHalt,natWords,natOld,natIx,natReals,natFront⟩ :=
    store_natural_directory rNaturalFields a pc (by decide +kernel) (by decide +kernel)
  let g0 := {g with pc := 0}
  obtain ⟨h,realRun,realHalt,realWords,realOld,realIx,realReals,realFront⟩ :=
    store_real_directory rRealFields g0 rfl (by decide +kernel) (by decide +kernel)
  let f := relocateState (storeNatFields rNaturalFields).length h
  have base : g0.indices 133005 = a.indices 133005 := natIx _ (by decide)
  have ix (k : ℕ) (high : 132700 ≤ k) : f.indices k = a.indices k :=
    (realIx k high).trans (natIx k high)
  have regs (k : ℕ) (high : 132700 ≤ k) : f.registers k = a.registers k :=
    (realReals k high).trans (natReals k high)
  have front : f.indices 31 = a.indices 31 := realFront.trans natFront
  have old (x : ℕ) (outside : ∀ o∈rNaturalFields.map Prod.fst++rRealFields.map Prod.fst,
      x ≠ a.indices 133005+o) : f.memory x = a.memory x := by
    apply (realOld x ?_).trans (natOld x ?_)
    · intro o member
      rw [base]
      exact outside o.1 (List.mem_append_right _ (List.mem_map.mpr ⟨o,member,rfl⟩))
    · intro o member
      exact outside o.1 (List.mem_append_left _ (List.mem_map.mpr ⟨o,member,rfl⟩))
  have afterRecord (x : ℕ) (large : a.indices 133005+21 ≤ x) : f.memory x = a.memory x := by
    apply old
    intro o member
    have small : o < 21 := by
      have all : ∀ o∈rNaturalFields.map Prod.fst++rRealFields.map Prod.fst, o < 21 := by decide +kernel
      exact all o member
    omega
  have resident : ResidentR f n b d m mat := by
    refine ⟨(ix _ (by decide)).trans r.count,(ix _ (by decide)).trans r.height,
      (ix _ (by decide)).trans r.bits,(regs _ (by decide)).trans r.mesh,
      (regs _ (by decide)).trans r.limit,(regs _ (by decide)).trans r.radix,
      (regs _ (by decide)).trans r.place,r.positive,r.small,r.budget,r.bounds,?_,?_,?_⟩
    · intro p; rw [ix _ (by cases p <;> decide),front]; exact r.cs p
    · intro p; rw [ix _ (by cases p <;> decide),front]; exact r.bs p
    · intro p
      rw [ix _ (by cases p <;> decide),ix _ (by cases p <;> decide)]
      exact ⟨fun j hj => (afterRecord _ (by have h := (away p).1; omega)).trans ((r.data p).columns j hj),
        fun i hi => (afterRecord _ (by have h := (away p).2; omega)).trans ((r.data p).biases i hi)⟩
  refine ⟨f,execute_sequence _ _ _ _ _ _ _ natRun natHalt realRun,
    halted_sequence _ _ _ realHalt,?_,?_,resident,old,ix,regs,front⟩
  · intro x member
    apply (realOld _ ?_).trans (natWords x member)
    intro y other
    rw [base]
    have no : x.1 ≠ y.1 := by
      have disjoint : ∀ x∈rNaturalFields, ∀ y∈rRealFields, x.1 ≠ y.1 := by decide +kernel
      exact disjoint x member y other
    omega
  · intro x member
    have word : f.memory (a.indices 133005+x.1) = g0.registers x.2 := by
      change h.memory (a.indices 133005+x.1) = g0.registers x.2
      simpa only [base] using realWords x member
    have high : 132700 ≤ x.2 := by
      have all : ∀ x∈rRealFields,132700 ≤ x.2 := by decide +kernel
      exact all x member
    exact word.trans (natReals x.2 high)

end NLARootBatch.TriangularPreparation
end


