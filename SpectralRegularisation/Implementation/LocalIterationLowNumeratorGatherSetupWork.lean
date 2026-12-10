module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologSSAWork

@[expose] public section

/-! Eight executed setters prepare a genuine d-by1 rectangular gather
from the original row-major source, in its original low-row order. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorGatherSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationLowNumeratorPrologProgram NLALocalIterationLowNumeratorCore
open NLALocalIterationLowNumeratorPrologSSA NLALocalIterationLowNumeratorLayout

theorem gather_values {original s : MachineState} {j q : ℕ} (h : Core original j q s) :
    let a:=run gatherAssignments s
    Core original j q a ∧ a.indices 0=original.indices 0 ∧ a.indices 1=1 ∧
      a.indices 2=original.indices 1 ∧ a.indices 3=1 ∧
      a.indices 15=original.indices 15+2*j ∧
      a.indices 16=NLALocalIterationLowNumeratorLayout.input (original.indices 0) (original.indices 1) (original.indices 31) := by
  let a:=run gatherAssignments s
  have hc : Core original j q a:=setup_core gatherAssignments (by simp [setups]) h
  have he:=setup_equations gatherAssignments (by simp [setups]) s
  have h42 : a.indices 119042=2*j := by
    have e:=he (.mul 119042 119016 119095) (by simp [gatherAssignments])
    change a.indices 119042=a.indices 119016*a.indices 119095 at e
    rw [hc.column,hc.two] at e
    exact e.trans (Nat.mul_comm j 2)
  have h43 : a.indices 119043=original.indices 15+2*j := by
    have e:=he (.add 119043 119010 119042) (by simp [gatherAssignments])
    change a.indices 119043=a.indices 119010+a.indices 119042 at e
    rwa [hc.source,h42] at e
  refine ⟨hc,?_,?_,?_,?_,?_,?_⟩
  · have e:=he (.add 0 119000 119093) (by simp [gatherAssignments])
    change a.indices 0=a.indices 119000+a.indices 119093 at e
    simpa only [hc.rows,hc.zero,Nat.add_zero] using e
  · exact he (.literal 1 1) (by simp [gatherAssignments])
  · have e:=he (.add 2 119001 119093) (by simp [gatherAssignments])
    change a.indices 2=a.indices 119001+a.indices 119093 at e
    simpa only [hc.width,hc.zero,Nat.add_zero] using e
  · exact he (.literal 3 1) (by simp [gatherAssignments])
  · have e:=he (.add 15 119043 119093) (by simp [gatherAssignments])
    change a.indices 15=a.indices 119043+a.indices 119093 at e
    simpa only [h43,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 16 119023 119093) (by simp [gatherAssignments])
    change a.indices 16=a.indices 119023+a.indices 119093 at e
    simpa only [hc.input,hc.zero,Nat.add_zero] using e

end NLALocalIterationLowNumeratorGatherSetup
end
