module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCoreWork

@[expose] public section

/-! All ordinary argument setters preserve the constructed permanent
metadata. Their high-index frame includes the whole unrelated namespace. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorPrologSSA
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationLowNumeratorPrologProgram NLALocalIterationLowNumeratorCore
open NLALocalIterationLowNumeratorInitializationData

def setups : List (List Assignment) := [gatherAssignments,dotAssignments,scaleAssignments,
  adjointAssignments,sumAssignments,subtractAssignments,squareAssignments]

theorem setups_safe : ∀ a∈setups,NLANaturalIndexSSA.Safe a := by decide

theorem setup_equations (as : List Assignment) (ha : as∈setups) (s : MachineState) :
    ∀ a∈as,(run as s).indices (destination a)=value a (run as s).indices :=
  NLANaturalIndexSSA.run_equations as (setups_safe as ha) s

theorem setup_protected (as : List Assignment) (ha : as∈setups) (s : MachineState)
    (i : ℕ) (hi : Protected i) : (run as s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ xs∈setups,∀ a∈xs,¬Protected (destination a) := by
    unfold setups gatherAssignments dotAssignments scaleAssignments adjointAssignments sumAssignments
      subtractAssignments squareAssignments Protected SavedIndex LayoutIndex destination
    decide
  intro a hh he
  exact hd as ha a hh (he ▸ hi)

theorem setup_outside (as : List Assignment) (ha : as∈setups) (s : MachineState)
    (i : ℕ) (hi : Outside i) : (run as s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ xs∈setups,∀ a∈xs,destination a < 59700 ∨
      (119000 <= destination a ∧ destination a < 119200) := by decide
  intro a hh he
  have h:=hd as ha a hh
  unfold Outside at hi
  omega

theorem setup_core {original s : MachineState} {j q : ℕ} (as : List Assignment) (ha : as∈setups)
    (h : Core original j q s) : Core original j q (run as s) :=
  h.transfer (setup_protected as ha s)

end NLALocalIterationLowNumeratorPrologSSA
end
