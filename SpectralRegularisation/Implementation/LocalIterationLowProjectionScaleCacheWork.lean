module

public import SpectralRegularisation.Implementation.LocalIterationLowProjectionScaleDataWork

@[expose] public section

/-! Internal immutable cache and initial counter for guarded projection
division. No flag is assumed nonzero and no output trace is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowProjectionScaleCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationLowProjectionScaleProgram NLALocalIterationLowProjectionScaleData

theorem Cache.transfer {count norms P t : ℕ} {s v : MachineState}
    (h : Cache count norms P t s) (hi : ∀ i,Protected i → v.indices i=s.indices i) :
    Cache count norms P t v :=
  ⟨⟨(hi _ (by unfold Protected;decide)).trans h.count_eq,
      (hi _ (by unfold Protected;decide)).trans h.norms_eq,
      (hi _ (by unfold Protected;decide)).trans h.source_eq⟩,
    (hi _ (by unfold Protected;decide)).trans h.counter,
    (hi _ (by unfold Protected;decide)).trans h.zero,
    (hi _ (by unfold Protected;decide)).trans h.one,
    (hi _ (by unfold Protected;decide)).trans h.two⟩

theorem initial_cache {count norms P : ℕ} {s : MachineState} (h : Inputs count norms P s) :
    Cache count norms P 0 (run initialAssignments s) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor <;> simp [initialAssignments,run,applyAssignment,value,destination,h.count_eq,h.norms_eq,h.source_eq]
  all_goals simp [initialAssignments,run,applyAssignment,value,destination]

theorem initial_prefix (count norms P : ℕ) (initial : MachineState) :
    Prefix count norms P 0 initial (run initialAssignments initial) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    omega
  · intro a _
    exact congrFun (run_memory initialAssignments initial) a
  · intro i hi
    apply run_index_outside
    simp [initialAssignments,destination]
    unfold Outside at hi
    omega
  · intro i _
    exact congrFun (run_reals initialAssignments initial) i

end NLALocalIterationLowProjectionScaleCache
end
