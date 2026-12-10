module

public import SpectralRegularisation.Implementation.RootSeedKrylovExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedKrylovMachine
open DeterministicSpectralRegularisation

theorem Output.hmatrix {s f : MachineState} (h : Output s f) :
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) f.memory=
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory := by
  ext row col
  exact h.h_words (row.val*s.indices 0+col.val) (flat_index_lt _ _ _ row.isLt col.isLt)

theorem Output.basis {s f : MachineState} (h : Output s f) :
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) f.memory=
      NLARootSeedKrylov.krylovMatrix
        (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory) := by
  rw [←NLARootSeedKrylovWordBridge.krylovWords_eq_krylovMatrix]
  ext row col
  exact h.basis_words row.val row.isLt col.val col.isLt

theorem Output.last_vector {s f : MachineState} (h : Output s f) (row : Fin (s.indices 0)) :
    NLAPolynomialDegree.readComplex f.memory (s.indices 18) row.val=
      NLARootSeedKrylov.krylovVector
        (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory) (s.indices 0) row :=
  (h.final_vector row.val row.isLt).trans
    (NLARootSeedKrylovWordBridge.powerWords_eq_krylovVector _ _ _ _ row)

theorem krylovProgram_basis_correct (s : MachineState) (hpc : s.pc=0) (hL : Layout s) :
    ∃t f, execute krylovProgram t s=some f ∧ Halted krylovProgram f ∧
      t ≤ 200*(s.indices 0+1)^3 ∧ Output s f ∧
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) f.memory=
        NLARootSeedKrylov.krylovMatrix
          (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory) ∧
      (∀row : Fin (s.indices 0), NLAPolynomialDegree.readComplex f.memory (s.indices 18) row.val=
        NLARootSeedKrylov.krylovVector
          (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory) (s.indices 0) row) := by
  obtain ⟨t,f,he,hh,ht,ho⟩:=krylovProgram_correct s hpc hL
  exact ⟨t,f,he,hh,ht,ho,ho.basis,ho.last_vector⟩

end NLARootSeedKrylovMachine
end
