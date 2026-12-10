module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGatherSetupWork

@[expose] public section

/-! Actual ordinary argument values for every remaining projection,
rectangular adjoint, residual subtraction and residual squared sum call.
No prepared trace or externally supplied norm occurs in these setters. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorPrologArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationLowNumeratorPrologProgram NLALocalIterationLowNumeratorCore
open NLALocalIterationLowNumeratorPrologSSA

theorem dot_values {original s : MachineState} {j q : ℕ} (h : Core original j q s) :
    let a:=run dotAssignments s
    Core original j q a ∧ a.indices 47014=original.indices 1 ∧
      a.indices 47000=original.indices 0 ∧
      a.indices 47001=1 ∧
      a.indices 47002=NLALocalIterationLowNumeratorLayout.basisStar (original.indices 0) (original.indices 1) (original.indices 31) ∧
      a.indices 47003=NLALocalIterationLowNumeratorLayout.input (original.indices 0) (original.indices 1) (original.indices 31) ∧
      a.indices 47004=NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31) := by
  let a:=run dotAssignments s
  have hc : Core original j q a:=setup_core dotAssignments (by simp [setups]) h
  have he:=setup_equations dotAssignments (by simp [setups]) s
  refine ⟨hc,?_,?_,?_,?_,?_,?_⟩
  · have e:=he (.add 47014 119001 119093) (by simp [dotAssignments])
    change a.indices 47014=a.indices 119001+a.indices 119093 at e
    simpa only [hc.width,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 47000 119000 119093) (by simp [dotAssignments])
    change a.indices 47000=a.indices 119000+a.indices 119093 at e
    simpa only [hc.rows,hc.zero,Nat.add_zero] using e
  · exact he (.literal 47001 1) (by simp [dotAssignments])
  · have e:=he (.add 47002 119020 119093) (by simp [dotAssignments])
    change a.indices 47002=a.indices 119020+a.indices 119093 at e
    simpa only [hc.basis_star,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 47003 119023 119093) (by simp [dotAssignments])
    change a.indices 47003=a.indices 119023+a.indices 119093 at e
    simpa only [hc.input,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 47004 119024 119093) (by simp [dotAssignments])
    change a.indices 47004=a.indices 119024+a.indices 119093 at e
    simpa only [hc.projection,hc.zero,Nat.add_zero] using e

theorem scale_values {original s : MachineState} {j q : ℕ} (h : Core original j q s) :
    let a:=run scaleAssignments s
    Core original j q a ∧ a.indices 119070=original.indices 1 ∧
      a.indices 119071=NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31) ∧
      a.indices 119072=NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31) := by
  let a:=run scaleAssignments s
  have hc : Core original j q a:=setup_core scaleAssignments (by simp [setups]) h
  have he:=setup_equations scaleAssignments (by simp [setups]) s
  refine ⟨hc,?_,?_,?_⟩
  · have e:=he (.add 119070 119001 119093) (by simp [scaleAssignments])
    change a.indices 119070=a.indices 119001+a.indices 119093 at e
    simpa only [hc.width,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 119071 119022 119093) (by simp [scaleAssignments])
    change a.indices 119071=a.indices 119022+a.indices 119093 at e
    simpa only [hc.norms,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 119072 119024 119093) (by simp [scaleAssignments])
    change a.indices 119072=a.indices 119024+a.indices 119093 at e
    simpa only [hc.projection,hc.zero,Nat.add_zero] using e

theorem adjoint_values {original s : MachineState} {j q : ℕ} (h : Core original j q s) :
    let a:=run adjointAssignments s
    Core original j q a ∧ a.indices 119050=original.indices 1 ∧
      a.indices 119051=original.indices 0 ∧
      a.indices 119052=NLALocalIterationLowNumeratorLayout.basisStar (original.indices 0) (original.indices 1) (original.indices 31) ∧
      a.indices 119053=NLALocalIterationLowNumeratorLayout.transposeBuffer (original.indices 0) (original.indices 1) (original.indices 31) ∧
      a.indices 119054=NLALocalIterationLowNumeratorLayout.basisPlain (original.indices 0) (original.indices 1) (original.indices 31) := by
  let a:=run adjointAssignments s
  have hc : Core original j q a:=setup_core adjointAssignments (by simp [setups]) h
  have he:=setup_equations adjointAssignments (by simp [setups]) s
  refine ⟨hc,?_,?_,?_,?_,?_⟩
  · have e:=he (.add 119050 119001 119093) (by simp [adjointAssignments])
    change a.indices 119050=a.indices 119001+a.indices 119093 at e
    simpa only [hc.width,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 119051 119000 119093) (by simp [adjointAssignments])
    change a.indices 119051=a.indices 119000+a.indices 119093 at e
    simpa only [hc.rows,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 119052 119020 119093) (by simp [adjointAssignments])
    change a.indices 119052=a.indices 119020+a.indices 119093 at e
    simpa only [hc.basis_star,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 119053 119025 119093) (by simp [adjointAssignments])
    change a.indices 119053=a.indices 119025+a.indices 119093 at e
    simpa only [hc.transpose_buffer,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 119054 119026 119093) (by simp [adjointAssignments])
    change a.indices 119054=a.indices 119026+a.indices 119093 at e
    simpa only [hc.basis_plain,hc.zero,Nat.add_zero] using e

theorem sum_values {original s : MachineState} {j q : ℕ} (h : Core original j q s) :
    let a:=run sumAssignments s
    Core original j q a ∧ a.indices 47014=original.indices 0 ∧
      a.indices 47000=original.indices 1 ∧
      a.indices 47001=1 ∧
      a.indices 47002=NLALocalIterationLowNumeratorLayout.basisPlain (original.indices 0) (original.indices 1) (original.indices 31) ∧
      a.indices 47003=NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31) ∧
      a.indices 47004=NLALocalIterationLowNumeratorLayout.sumVector (original.indices 0) (original.indices 1) (original.indices 31) := by
  let a:=run sumAssignments s
  have hc : Core original j q a:=setup_core sumAssignments (by simp [setups]) h
  have he:=setup_equations sumAssignments (by simp [setups]) s
  refine ⟨hc,?_,?_,?_,?_,?_,?_⟩
  · have e:=he (.add 47014 119000 119093) (by simp [sumAssignments])
    change a.indices 47014=a.indices 119000+a.indices 119093 at e
    simpa only [hc.rows,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 47000 119001 119093) (by simp [sumAssignments])
    change a.indices 47000=a.indices 119001+a.indices 119093 at e
    simpa only [hc.width,hc.zero,Nat.add_zero] using e
  · exact he (.literal 47001 1) (by simp [sumAssignments])
  · have e:=he (.add 47002 119026 119093) (by simp [sumAssignments])
    change a.indices 47002=a.indices 119026+a.indices 119093 at e
    simpa only [hc.basis_plain,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 47003 119024 119093) (by simp [sumAssignments])
    change a.indices 47003=a.indices 119024+a.indices 119093 at e
    simpa only [hc.projection,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 47004 119027 119093) (by simp [sumAssignments])
    change a.indices 47004=a.indices 119027+a.indices 119093 at e
    simpa only [hc.sum_vector,hc.zero,Nat.add_zero] using e

theorem subtract_values {original s : MachineState} {j q : ℕ} (h : Core original j q s) :
    let a:=run subtractAssignments s
    Core original j q a ∧ a.indices 0=2*original.indices 0 ∧
      a.indices 15=NLALocalIterationLowNumeratorLayout.input (original.indices 0) (original.indices 1) (original.indices 31) ∧
      a.indices 16=NLALocalIterationLowNumeratorLayout.sumVector (original.indices 0) (original.indices 1) (original.indices 31) ∧
      a.indices 17=NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31) := by
  let a:=run subtractAssignments s
  have hc : Core original j q a:=setup_core subtractAssignments (by simp [setups]) h
  have he:=setup_equations subtractAssignments (by simp [setups]) s
  refine ⟨hc,?_,?_,?_,?_⟩
  · have e:=he (.add 0 119006 119093) (by simp [subtractAssignments])
    change a.indices 0=a.indices 119006+a.indices 119093 at e
    simpa only [hc.twiceRows,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 15 119023 119093) (by simp [subtractAssignments])
    change a.indices 15=a.indices 119023+a.indices 119093 at e
    simpa only [hc.input,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 16 119027 119093) (by simp [subtractAssignments])
    change a.indices 16=a.indices 119027+a.indices 119093 at e
    simpa only [hc.sum_vector,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 17 119028 119093) (by simp [subtractAssignments])
    change a.indices 17=a.indices 119028+a.indices 119093 at e
    simpa only [hc.residual,hc.zero,Nat.add_zero] using e

theorem square_values {original s : MachineState} {j q : ℕ} (h : Core original j q s) :
    let a:=run squareAssignments s
    Core original j q a ∧ a.indices 59000=original.indices 0 ∧
      a.indices 59001=NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31) ∧
      a.indices 59002=1 := by
  let a:=run squareAssignments s
  have hc : Core original j q a:=setup_core squareAssignments (by simp [setups]) h
  have he:=setup_equations squareAssignments (by simp [setups]) s
  refine ⟨hc,?_,?_,?_⟩
  · have e:=he (.add 59000 119000 119093) (by simp [squareAssignments])
    change a.indices 59000=a.indices 119000+a.indices 119093 at e
    simpa only [hc.rows,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 59001 119028 119093) (by simp [squareAssignments])
    change a.indices 59001=a.indices 119028+a.indices 119093 at e
    simpa only [hc.residual,hc.zero,Nat.add_zero] using e
  · exact he (.literal 59002 1) (by simp [squareAssignments])

end NLALocalIterationLowNumeratorPrologArguments
end
