module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorConjugateCopyDataWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Every conjugation/copy argument follows from actual ordinary setters;
no ready call state or successful trace is an input to the raw helper. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorConjugateCopyArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationLowNumeratorConjugateCopyProgram NLALocalIterationLowNumeratorConjugateCopyData

theorem initial_index (s : MachineState) (i : ℕ) (hi : i≠119090) :
    (run initialAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simpa [initialAssignments,destination] using hi

theorem initial_cache {count S T D : ℕ} {s : MachineState} (h : Inputs count S T D s) :
    Cache count S T D (run initialAssignments s) := by
  refine ⟨⟨(initial_index s _ (by decide)).trans h.count_eq,
    (initial_index s _ (by decide)).trans h.source_eq,
    (initial_index s _ (by decide)).trans h.temporary_eq,
    (initial_index s _ (by decide)).trans h.destination_eq⟩,?_⟩
  exact NLANaturalIndexSSA.run_equations initialAssignments (by decide) s (.literal 119090 0) (by simp [initialAssignments])

def setups : List (List Assignment) := [conjugateAssignments,copyAssignments]

theorem setups_safe : ∀ xs∈setups,NLANaturalIndexSSA.Safe xs := by decide

theorem setup_protected (xs : List Assignment) (hx : xs∈setups) (s : MachineState) (i : ℕ) (hi : Protected i) :
    (run xs s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ ys∈setups,∀ a∈ys,¬Protected (destination a) := by unfold Protected setups conjugateAssignments copyAssignments destination;decide
  intro a ha he
  exact hd xs hx a ha (he ▸ hi)

theorem setup_outside (xs : List Assignment) (hx : xs∈setups) (s : MachineState) (i : ℕ) (hi : Outside i) :
    (run xs s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ ys∈setups,∀ a∈ys,destination a < 59700 ∨ (116060 <= destination a ∧ destination a <= 116092) := by decide
  intro a ha he
  have h:=hd xs hx a ha
  unfold Outside at hi
  omega

theorem setup_cache {count S T D : ℕ} {s : MachineState} (xs : List Assignment) (hx : xs∈setups)
    (h : Cache count S T D s) : Cache count S T D (run xs s) := h.transfer (setup_protected xs hx s)

theorem conjugate_values {count S T D : ℕ} {s : MachineState} (h : Cache count S T D s) :
    let a:=run conjugateAssignments s
    Cache count S T D a ∧ NLALocalIterationMixedMomentConjugateData.Cache count S T a ∧ a.indices 116070=0 := by
  let a:=run conjugateAssignments s
  have hc : Cache count S T D a:=setup_cache conjugateAssignments (by simp [setups]) h
  have he:=NLANaturalIndexSSA.run_equations conjugateAssignments (setups_safe _ (by simp [setups])) s
  refine ⟨hc,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · have e:=he (.add 116060 119050 119090) (by simp [conjugateAssignments])
    change a.indices 116060=a.indices 119050+a.indices 119090 at e
    simpa only [hc.count_eq,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 116061 119051 119090) (by simp [conjugateAssignments])
    change a.indices 116061=a.indices 119051+a.indices 119090 at e
    simpa only [hc.source_eq,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 116062 119052 119090) (by simp [conjugateAssignments])
    change a.indices 116062=a.indices 119052+a.indices 119090 at e
    simpa only [hc.temporary_eq,hc.zero,Nat.add_zero] using e
  · exact he (.literal 116090 0) (by simp [conjugateAssignments])
  · exact he (.literal 116091 1) (by simp [conjugateAssignments])
  · exact he (.literal 116092 2) (by simp [conjugateAssignments])
  · exact he (.literal 116070 0) (by simp [conjugateAssignments])

theorem copy_values {count S T D : ℕ} {s : MachineState} (h : Cache count S T D s) :
    let a:=run copyAssignments s
    Cache count S T D a ∧ a.indices 0=count ∧ a.indices 15=T ∧ a.indices 16=D := by
  let a:=run copyAssignments s
  have hc : Cache count S T D a:=setup_cache copyAssignments (by simp [setups]) h
  have he:=NLANaturalIndexSSA.run_equations copyAssignments (setups_safe _ (by simp [setups])) s
  refine ⟨hc,?_,?_,?_⟩
  · have e:=he (.add 0 119050 119090) (by simp [copyAssignments])
    change a.indices 0=a.indices 119050+a.indices 119090 at e
    simpa only [hc.count_eq,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 15 119052 119090) (by simp [copyAssignments])
    change a.indices 15=a.indices 119052+a.indices 119090 at e
    simpa only [hc.temporary_eq,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 16 119053 119090) (by simp [copyAssignments])
    change a.indices 16=a.indices 119053+a.indices 119090 at e
    simpa only [hc.destination_eq,hc.zero,Nat.add_zero] using e

end NLALocalIterationLowNumeratorConjugateCopyArguments
end
