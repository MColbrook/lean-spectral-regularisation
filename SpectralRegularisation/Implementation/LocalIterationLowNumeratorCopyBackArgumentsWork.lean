module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorConjugateCopyExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorUpdateGeometryWork

@[expose] public section

/-! Actual early row destinations and conjugate/copyback arguments.
Normalized vectors update one basis-adjoint row; current projection
coefficients update one coefficient-adjoint row in original order. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCopyBackArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorInitializationData
open NLALocalIterationLowNumeratorLayout

def normalizedAssignments : List Assignment := [
  .mul 119042 119016 119000,.mul 119043 119042 119095,.add 119044 119020 119043,
  .add 119050 119000 119093,.add 119051 119029 119093,.add 119052 119030 119093,.add 119053 119044 119093]

def coefficientAssignments : List Assignment := [
  .mul 119042 119016 119001,.mul 119043 119042 119095,.add 119044 119021 119043,
  .add 119050 119001 119093,.add 119051 119024 119093,.add 119052 119032 119093,.add 119053 119044 119093]

def setups : List (List Assignment) := [normalizedAssignments,coefficientAssignments]

theorem assignment_lengths : normalizedAssignments.length=7 ∧ coefficientAssignments.length=7 := ⟨rfl,rfl⟩

theorem setups_safe : ∀ xs∈setups,NLANaturalIndexSSA.Safe xs := by decide

theorem setup_protected (xs : List Assignment) (hx : xs∈setups) (s : MachineState) (i : ℕ) (hi : Protected i) :
    (run xs s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ ys∈setups,∀ a∈ys,¬Protected (destination a) := by
    unfold Protected SavedIndex LayoutIndex setups normalizedAssignments coefficientAssignments destination
    decide
  intro a ha he
  exact hd xs hx a ha (he ▸ hi)

theorem setup_outside (xs : List Assignment) (hx : xs∈setups) (s : MachineState) (i : ℕ) (hi : Outside i) :
    (run xs s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ ys∈setups,∀ a∈ys,119000 <= destination a ∧ destination a < 119200 := by decide
  intro a ha he
  have h:=hd xs hx a ha
  unfold Outside at hi
  omega

theorem setup_core {original s : MachineState} {j q : ℕ} (xs : List Assignment) (hx : xs∈setups)
    (h : Core original j q s) : Core original j q (run xs s) := h.transfer (setup_protected xs hx s)

theorem normalized_values {original s : MachineState} {j q : ℕ} (h : Core original j q s) :
    let a:=run normalizedAssignments s
    Core original j q a ∧ NLALocalIterationLowNumeratorConjugateCopyData.Inputs (original.indices 0)
      (NLALocalIterationLowNumeratorLayout.normalized (original.indices 0) (original.indices 1) (original.indices 31))
      (normalizedStar (original.indices 0) (original.indices 1) (original.indices 31))
      (basisStar (original.indices 0) (original.indices 1) (original.indices 31)+2*(j*original.indices 0)) a := by
  let a:=run normalizedAssignments s
  have hc : Core original j q a:=setup_core normalizedAssignments (by simp [setups]) h
  have he:=NLANaturalIndexSSA.run_equations normalizedAssignments (setups_safe _ (by simp [setups])) s
  have h42 : a.indices 119042=j*original.indices 0 := by
    have e:=he (.mul 119042 119016 119000) (by simp [normalizedAssignments])
    change a.indices 119042=a.indices 119016*a.indices 119000 at e
    rwa [hc.column,hc.rows] at e
  have h43 : a.indices 119043=2*(j*original.indices 0) := by
    have e:=he (.mul 119043 119042 119095) (by simp [normalizedAssignments])
    change a.indices 119043=a.indices 119042*a.indices 119095 at e
    rw [h42,hc.two] at e
    exact e.trans (Nat.mul_comm _ 2)
  have h44 : a.indices 119044=basisStar (original.indices 0) (original.indices 1) (original.indices 31)+2*(j*original.indices 0) := by
    have e:=he (.add 119044 119020 119043) (by simp [normalizedAssignments])
    change a.indices 119044=a.indices 119020+a.indices 119043 at e
    rwa [hc.basis_star,h43] at e
  refine ⟨hc,⟨?_,?_,?_,?_⟩⟩
  · have e:=he (.add 119050 119000 119093) (by simp [normalizedAssignments])
    change a.indices 119050=a.indices 119000+a.indices 119093 at e
    simpa only [hc.rows,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 119051 119029 119093) (by simp [normalizedAssignments])
    change a.indices 119051=a.indices 119029+a.indices 119093 at e
    simpa only [hc.normalized,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 119052 119030 119093) (by simp [normalizedAssignments])
    change a.indices 119052=a.indices 119030+a.indices 119093 at e
    simpa only [hc.normalized_star,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 119053 119044 119093) (by simp [normalizedAssignments])
    change a.indices 119053=a.indices 119044+a.indices 119093 at e
    simpa only [h44,hc.zero,Nat.add_zero] using e

theorem coefficient_values {original s : MachineState} {j q : ℕ} (h : Core original j q s) :
    let a:=run coefficientAssignments s
    Core original j q a ∧ NLALocalIterationLowNumeratorConjugateCopyData.Inputs (original.indices 1)
      (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31))
      (coefficientTempStar (original.indices 0) (original.indices 1) (original.indices 31))
      (coefficientStar (original.indices 0) (original.indices 1) (original.indices 31)+2*(j*original.indices 1)) a := by
  let a:=run coefficientAssignments s
  have hc : Core original j q a:=setup_core coefficientAssignments (by simp [setups]) h
  have he:=NLANaturalIndexSSA.run_equations coefficientAssignments (setups_safe _ (by simp [setups])) s
  have h42 : a.indices 119042=j*original.indices 1 := by
    have e:=he (.mul 119042 119016 119001) (by simp [coefficientAssignments])
    change a.indices 119042=a.indices 119016*a.indices 119001 at e
    rwa [hc.column,hc.width] at e
  have h43 : a.indices 119043=2*(j*original.indices 1) := by
    have e:=he (.mul 119043 119042 119095) (by simp [coefficientAssignments])
    change a.indices 119043=a.indices 119042*a.indices 119095 at e
    rw [h42,hc.two] at e
    exact e.trans (Nat.mul_comm _ 2)
  have h44 : a.indices 119044=coefficientStar (original.indices 0) (original.indices 1) (original.indices 31)+2*(j*original.indices 1) := by
    have e:=he (.add 119044 119021 119043) (by simp [coefficientAssignments])
    change a.indices 119044=a.indices 119021+a.indices 119043 at e
    rwa [hc.coefficient_star,h43] at e
  refine ⟨hc,⟨?_,?_,?_,?_⟩⟩
  · have e:=he (.add 119050 119001 119093) (by simp [coefficientAssignments])
    change a.indices 119050=a.indices 119001+a.indices 119093 at e
    simpa only [hc.width,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 119051 119024 119093) (by simp [coefficientAssignments])
    change a.indices 119051=a.indices 119024+a.indices 119093 at e
    simpa only [hc.projection,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 119052 119032 119093) (by simp [coefficientAssignments])
    change a.indices 119052=a.indices 119032+a.indices 119093 at e
    simpa only [hc.coefficient_temp_star,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 119053 119044 119093) (by simp [coefficientAssignments])
    change a.indices 119053=a.indices 119044+a.indices 119093 at e
    simpa only [h44,hc.zero,Nat.add_zero] using e

end NLALocalIterationLowNumeratorCopyBackArguments
end
