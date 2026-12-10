module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorNormalizeProgramWork

@[expose] public section

/-! Ordinary setup values for positive residual normalization and the
actual post-normalization squared-sum loop. Every argument is computed. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorNormalizeArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorNormalizeProgram

def setups : List (List Assignment) := [normalizeAssignments,squareAssignments]

theorem setup_safe : ∀ xs∈setups,NLANaturalIndexSSA.Safe xs := by decide

theorem setup_high (xs : List Assignment) (hx : xs∈setups) (s : MachineState) (i : ℕ) (hi : 59700 <= i) :
    (run xs s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ ys∈setups,∀ a∈ys,destination a < 59700 := by decide
  intro a ha he
  have h:=hd xs hx a ha
  omega

theorem setup_core {original s : MachineState} {j q : ℕ} (xs : List Assignment) (hx : xs∈setups)
    (h : Core original j q s) : Core original j q (run xs s) :=
  h.transfer (fun i hi=>setup_high xs hx s i (by have h:=protected_high i hi;omega))

theorem normalize_values {original s : MachineState} {j q : ℕ} (h : Core original j q s) :
    let a:=run normalizeAssignments s
    Core original j q a ∧ a.indices 59000=original.indices 0 ∧
      a.indices 59001=NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31) ∧
      a.indices 59002=1 ∧ a.indices 59600=NLALocalIterationLowNumeratorLayout.normalized (original.indices 0) (original.indices 1) (original.indices 31) := by
  let a:=run normalizeAssignments s
  have hc : Core original j q a:=setup_core normalizeAssignments (by simp [setups]) h
  have he:=NLANaturalIndexSSA.run_equations normalizeAssignments (setup_safe _ (by simp [setups])) s
  refine ⟨hc,?_,?_,?_,?_⟩
  · have e:=he (.add 59000 119000 119093) (by simp [normalizeAssignments])
    change a.indices 59000=a.indices 119000+a.indices 119093 at e
    simpa only [hc.rows,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 59001 119028 119093) (by simp [normalizeAssignments])
    change a.indices 59001=a.indices 119028+a.indices 119093 at e
    simpa only [hc.residual,hc.zero,Nat.add_zero] using e
  · exact he (.literal 59002 1) (by simp [normalizeAssignments])
  · have e:=he (.add 59600 119029 119093) (by simp [normalizeAssignments])
    change a.indices 59600=a.indices 119029+a.indices 119093 at e
    simpa only [hc.normalized,hc.zero,Nat.add_zero] using e

theorem square_values {original s : MachineState} {j q : ℕ} (h : Core original j q s) :
    let a:=run squareAssignments s
    Core original j q a ∧ a.indices 59000=original.indices 0 ∧
      a.indices 59001=NLALocalIterationLowNumeratorLayout.normalized (original.indices 0) (original.indices 1) (original.indices 31) ∧ a.indices 59002=1 := by
  let a:=run squareAssignments s
  have hc : Core original j q a:=setup_core squareAssignments (by simp [setups]) h
  have he:=NLANaturalIndexSSA.run_equations squareAssignments (setup_safe _ (by simp [setups])) s
  refine ⟨hc,?_,?_,?_⟩
  · have e:=he (.add 59000 119000 119093) (by simp [squareAssignments])
    change a.indices 59000=a.indices 119000+a.indices 119093 at e
    simpa only [hc.rows,hc.zero,Nat.add_zero] using e
  · have e:=he (.add 59001 119029 119093) (by simp [squareAssignments])
    change a.indices 59001=a.indices 119029+a.indices 119093 at e
    simpa only [hc.normalized,hc.zero,Nat.add_zero] using e
  · exact he (.literal 59002 1) (by simp [squareAssignments])

end NLALocalIterationLowNumeratorNormalizeArguments
end
