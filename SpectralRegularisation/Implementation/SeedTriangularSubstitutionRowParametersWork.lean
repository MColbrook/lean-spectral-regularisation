module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionRowSetupWork
public import SpectralRegularisation.Implementation.SeedDescendingVandermondeMemoryWork

@[expose] public section

/-! Persistent addresses after the executed row setup. Later kernels and
ABI setters write only low natural registers, retaining these equations. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionRowParameters
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLASeedTriangularSubstitutionRowProgram NLASeedTriangularSubstitutionRowSetup
  NLASeedDescendingVandermondeMemory

structure Pointers (initial current : MachineState) : Prop where
  count : current.indices 101000=initial.indices 101000
  matrix : current.indices 101001=initial.indices 101001
  values : current.indices 101002=initial.indices 101002
  basis : current.indices 101003=initial.indices 101003
  scratch : current.indices 101004=initial.indices 101004
  row : current.indices 101101=initial.indices 101101
  column : current.indices 101100=initial.indices 101100
  target : current.indices 101113=initial.indices 101003+2*(initial.indices 101101*initial.indices 101000+initial.indices 101100)
  diagonal : current.indices 101118=initial.indices 101001+2*(initial.indices 101101*initial.indices 101000+initial.indices 101101)
  diagonal_imag : current.indices 101119=initial.indices 101001+2*(initial.indices 101101*initial.indices 101000+initial.indices 101101)+1
  value : current.indices 101120=initial.indices 101002+2*initial.indices 101100
  value_imag : current.indices 101121=initial.indices 101002+2*initial.indices 101100+1
  inverse : current.indices 101005=initial.indices 101004+2
  inverse_imag : current.indices 101122=initial.indices 101004+3
  zero : current.indices 101190=0
  one : current.indices 101191=1
  two : current.indices 101192=2

theorem Pointers.transfer {initial current final : MachineState} (h : Pointers initial current)
    (hf : ∀ r,101000 ≤ r → final.indices r=current.indices r) : Pointers initial final := by
  exact ⟨(hf _ (by omega)).trans h.count,(hf _ (by omega)).trans h.matrix,
    (hf _ (by omega)).trans h.values,(hf _ (by omega)).trans h.basis,
    (hf _ (by omega)).trans h.scratch,(hf _ (by omega)).trans h.row,
    (hf _ (by omega)).trans h.column,(hf _ (by omega)).trans h.target,
    (hf _ (by omega)).trans h.diagonal,(hf _ (by omega)).trans h.diagonal_imag,
    (hf _ (by omega)).trans h.value,(hf _ (by omega)).trans h.value_imag,
    (hf _ (by omega)).trans h.inverse,(hf _ (by omega)).trans h.inverse_imag,
    (hf _ (by omega)).trans h.zero,(hf _ (by omega)).trans h.one,(hf _ (by omega)).trans h.two⟩

theorem Pointers.pc_transfer {initial current : MachineState} (h : Pointers initial current)
    (inputPC outputPC : ℕ) : Pointers {initial with pc:=inputPC} {current with pc:=outputPC} :=
  ⟨h.count,h.matrix,h.values,h.basis,h.scratch,h.row,h.column,h.target,h.diagonal,h.diagonal_imag,
    h.value,h.value_imag,h.inverse,h.inverse_imag,h.zero,h.one,h.two⟩

theorem prepared_pointers (initial : MachineState) : Pointers initial (run setupAssignments initial) := by
  obtain ⟨hInv,hTarget,hDiag,hDiagIm,hValue,hValueIm,hInvIm,hZ,hOne,hTwo,hN,hStride,hLeft,hRight,hOut⟩:=setup_values initial
  refine ⟨?_,?_,?_,?_,?_,?_,?_,hTarget,hDiag,hDiagIm,hValue,hValueIm,hInv,hInvIm,hZ,hOne,hTwo⟩ <;>
    exact setup_index_frame _ _ (by dsimp [StableIndex];decide)

theorem prepared_dot_abi (initial : MachineState) :
    (run setupAssignments initial).indices 0=initial.indices 101000 ∧
    (run setupAssignments initial).indices 1=initial.indices 101000 ∧
    (run setupAssignments initial).indices 15=initial.indices 101001+2*(initial.indices 101101*initial.indices 101000) ∧
    (run setupAssignments initial).indices 16=initial.indices 101003+2*initial.indices 101100 ∧
    (run setupAssignments initial).indices 17=initial.indices 101004 := by
  obtain ⟨hInv,hTarget,hDiag,hDiagIm,hValue,hValueIm,hInvIm,hZ,hOne,hTwo,hN,hStride,hLeft,hRight,hOut⟩:=setup_values initial
  exact ⟨hN,hStride,hLeft,hRight,hOut⟩

theorem inverse_index_frame (s : MachineState) (i : ℕ) (hi : 101000 ≤ i) :
    (run inverseAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [inverseAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl <;> simp [destination] <;> omega

theorem product_index_frame (s : MachineState) (i : ℕ) (hi : 101000 ≤ i) :
    (run productAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [productAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl <;> simp [destination] <;> omega

theorem inverse_abi {initial current : MachineState} (h : Pointers initial current) :
    (run inverseAssignments current).indices 16=initial.indices 101004+2 ∧
    (run inverseAssignments current).indices 17=initial.indices 101004+2 := by
  simp [inverseAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value,h.inverse,h.zero]

theorem product_abi {initial current : MachineState} (h : Pointers initial current) :
    (run productAssignments current).indices 16=initial.indices 101004 ∧
    (run productAssignments current).indices 17=initial.indices 101004+2 ∧
    (run productAssignments current).indices 18=initial.indices 101003+
      2*(initial.indices 101101*initial.indices 101000+initial.indices 101100) := by
  simp [productAssignments,run,applyAssignment,destination,NLANaturalIndexCode.value,h.scratch,h.inverse,h.target,h.zero]

theorem Pointers.adjacency {initial current : MachineState} (h : Pointers initial current) :
    current.indices 101119=current.indices 101118+1 ∧
    current.indices 101121=current.indices 101120+1 ∧
    current.indices 101122=current.indices 101005+1 := by
  rw [h.diagonal_imag,h.diagonal,h.value_imag,h.value,h.inverse_imag,h.inverse]
  omega

theorem Pointers.address_bounds {initial current : MachineState} (h : Pointers initial current)
    (hi : initial.indices 101101 < initial.indices 101000)
    (hj : initial.indices 101100 < initial.indices 101000)
    (hT : initial.indices 101001+2*(initial.indices 101000*initial.indices 101000) ≤ initial.indices 101003)
    (hV : initial.indices 101002+2*initial.indices 101000 ≤ initial.indices 101003)
    (hS : initial.indices 101003+2*(initial.indices 101000*initial.indices 101000) ≤ initial.indices 101004) :
    current.indices 101118 < initial.indices 101004 ∧ current.indices 101119 < initial.indices 101004 ∧
    current.indices 101120 < initial.indices 101004 ∧ current.indices 101121 < initial.indices 101004 ∧
    initial.indices 101003 ≤ current.indices 101113 ∧ current.indices 101113+1 < initial.indices 101004 := by
  have hd:=flatten_lt (initial.indices 101000) (initial.indices 101101) (initial.indices 101101) hi hi
  have hs:=flatten_lt (initial.indices 101000) (initial.indices 101101) (initial.indices 101100) hi hj
  rw [h.diagonal,h.diagonal_imag,h.value,h.value_imag,h.target]
  omega

end NLASeedTriangularSubstitutionRowParameters
end
