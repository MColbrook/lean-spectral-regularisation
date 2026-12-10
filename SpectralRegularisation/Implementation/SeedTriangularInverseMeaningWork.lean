module

public import SpectralRegularisation.Implementation.SeedTriangularInverseEndpointWork
public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionAllocatedTransferWork

@[expose] public section

/-! The inverse kernel's invertibility condition is discharged by the actual
computed substitution basis. Mathlib's uniqueness of a matrix inverse
identifies the physically written inverse with its nonsingular inverse. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularInverse
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLASeedTriangularInverseProgram

theorem Result.inverse_eq {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    readMatrix final.memory (final.indices 91083) (initial.indices 0)=
      (readMatrix initial.memory (initial.indices 91082) (initial.indices 0))⁻¹ :=
  (Matrix.inv_eq_left_inv h.left_inverse).symm

theorem Result.basis_pointer {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    final.indices 91082=initial.indices 91082 :=
  h.high_indices _ (by decide) (Or.inl (by decide)) (by decide)

theorem Result.basis_preserved {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (hSpan : initial.indices 91082+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    readMatrix final.memory (final.indices 91082) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 91082) (initial.indices 0) := by
  rw [h.basis_pointer]
  exact NLASeedEigenvectorDirectMeaning.matrix_prefix _ _ _ _ _ hSpan h.prefix

theorem Result.physical_inverses {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (hSpan : initial.indices 91082+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    readMatrix final.memory (final.indices 91083) (final.indices 0)*
        readMatrix final.memory (final.indices 91082) (final.indices 0)=1 ∧
      readMatrix final.memory (final.indices 91082) (final.indices 0)*
        readMatrix final.memory (final.indices 91083) (final.indices 0)=1 := by
  rw [h.dimension,h.basis_preserved hSpan]
  exact ⟨h.left_inverse,h.right_inverse⟩

theorem inverse_after_substitution (q R : ℕ) (kernel : Program) (C : ℝ)
    (hq : 2 ≤ q) (hC : 0 ≤ C)
    (hBackend : NLAExternalUniformInverseBackend.StandaloneSpec kernel q R 3 C)
    (beforeS current : MachineState)
    (hS : NLASeedTriangularSubstitutionAllocated.Result beforeS current)
    (hp : current.pc=0) (hn : 2 ≤ beforeS.indices 0) :
    ∃ ticks final,execute (inverseProgram q R kernel) ticks current=some final ∧
      Halted (inverseProgram q R kernel) final ∧ final.pc=kernel.length+70 ∧
      (ticks:ℝ) ≤ (C+71)*((beforeS.indices 0:ℝ)+1)^3 ∧ Result q R current final := by
  have hnCurrent : 2 ≤ current.indices 0 := by rw [hS.dimension];exact hn
  obtain ⟨ticks,final,he,hh,hpc,hClock,hResult⟩:=
    inverseProgram_correct q R kernel C hq hC hBackend current hp hnCurrent hS.basis_span hS.current_unit
  refine ⟨ticks,final,he,hh,hpc,?_,hResult⟩
  simpa only [hS.dimension] using hClock

theorem exists_fixed_inverse_after_substitution :
    ∃ (q R : ℕ) (C : ℝ) (kernel p : Program),2 ≤ q ∧ q*q ≤ R ∧ 0 < C ∧
      p=inverseProgram q R kernel ∧
      ∀ beforeS current : MachineState,
        NLASeedTriangularSubstitutionAllocated.Result beforeS current →
        current.pc=0 → 2 ≤ beforeS.indices 0 →
        ∃ ticks final,execute p ticks current=some final ∧ Halted p final ∧
          final.pc=kernel.length+70 ∧ (ticks:ℝ) ≤ C*((beforeS.indices 0:ℝ)+1)^3 ∧
          Result q R current final := by
  obtain ⟨q,R,C,kernel,hq,hRank,hC,hBackend,hCaller⟩:=
    NLARootCubicInverseClient.exists_fixed_inverse_program_cubic
  refine ⟨q,R,C+71,kernel,inverseProgram q R kernel,hq,hRank,by linarith,rfl,?_⟩
  intro beforeS current hS hp hn
  exact inverse_after_substitution q R kernel C hq hC.le hBackend beforeS current hS hp hn

end NLASeedTriangularInverse
end
