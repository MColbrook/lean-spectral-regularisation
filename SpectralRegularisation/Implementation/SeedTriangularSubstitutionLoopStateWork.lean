module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionStateWork
public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionInvariantWork
public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionRowGeometryWork

@[expose] public section

/-! Persistent machine and memory invariants for the two ordinary loops. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionLoopState
open DeterministicSpectralRegularisation NLAComplexSelectionMemory
  NLASeedTriangularSubstitutionProgram NLASeedTriangularSubstitutionState
  NLASeedTriangularSubstitutionInvariant NLASeedDescendingVandermondeMemory

structure OuterInvariant (n matrixBase valuesBase basisBase scratchBase j : ℕ)
    (initial s : MachineState) : Prop extends Parameters n matrixBase valuesBase basisBase scratchBase s where
  pc : s.pc=address 2
  column : s.indices 101100=j
  words : Outer n matrixBase valuesBase basisBase initial.memory s.memory j
  memory : ∀ x,(x < basisBase ∨ basisBase+2*(n*n) ≤ x) →
    (x < scratchBase ∨ scratchBase+4 ≤ x) → s.memory x=initial.memory x

structure InnerInvariant (n matrixBase valuesBase basisBase scratchBase j i : ℕ)
    (initial s : MachineState) : Prop extends Parameters n matrixBase valuesBase basisBase scratchBase s where
  pc : s.pc=address 5
  column : s.indices 101100=j
  row : s.indices 101101=i
  words : Inner n matrixBase valuesBase basisBase initial.memory s.memory j i
  memory : ∀ x,(x < basisBase ∨ basisBase+2*(n*n) ≤ x) →
    (x < scratchBase ∨ scratchBase+4 ≤ x) → s.memory x=initial.memory x

theorem OuterInvariant.pc_reset {n matrix values basis scratch j : ℕ} {initial s : MachineState}
    (h : OuterInvariant n matrix values basis scratch j initial s) :
    OuterInvariant n matrix values basis scratch j initial {s with pc:=address 2} :=
  ⟨h.toParameters.pc_transfer _,rfl,h.column,h.words,h.memory⟩

theorem InnerInvariant.pc_reset {n matrix values basis scratch j i : ℕ} {initial s : MachineState}
    (h : InnerInvariant n matrix values basis scratch j i initial s) :
    InnerInvariant n matrix values basis scratch j i initial {s with pc:=address 5} :=
  ⟨h.toParameters.pc_transfer _,rfl,h.column,h.row,h.words,h.memory⟩

theorem prefix_word (n basis scratch : ℕ) (initial current : MachineState)
    (hS : basis+2*(n*n) ≤ scratch)
    (hm : ∀ x,(x < basis ∨ basis+2*(n*n) ≤ x) →
      (x < scratch ∨ scratch+4 ≤ x) → current.memory x=initial.memory x)
    (source count t : ℕ) (hSource : source+2*count ≤ basis) (ht : t < count) :
    word current.memory source t=word initial.memory source t := by
  apply Complex.ext
  · exact hm _ (Or.inl (by omega)) (Or.inl (by omega))
  · exact hm _ (Or.inl (by omega)) (Or.inl (by omega))

theorem row_memory_frame (n matrix values basis scratch j i : ℕ)
    (initial before after : MachineState)
    (hP : Parameters n matrix values basis scratch before)
    (hi : before.indices 101101=i) (hj : before.indices 101100=j)
    (hir : i < n) (hjr : j < n)
    (hm : ∀ x,(x < basis ∨ basis+2*(n*n) ≤ x) →
      (x < scratch ∨ scratch+4 ≤ x) → before.memory x=initial.memory x)
    (hr : NLASeedTriangularSubstitutionRow.Result before after) :
    ∀ x,(x < basis ∨ basis+2*(n*n) ≤ x) →
      (x < scratch ∨ scratch+4 ≤ x) → after.memory x=initial.memory x := by
  intro x hx hs
  have ht:=flatten_lt n i j hir hjr
  have hframe:=hr.memory x
    (by rw [hP.basis,hi,hP.count,hj];omega)
    (by rw [hP.basis,hi,hP.count,hj];omega)
    (by simpa only [hP.scratch] using hs)
  exact hframe.trans (hm x hx hs)

end NLASeedTriangularSubstitutionLoopState
end
