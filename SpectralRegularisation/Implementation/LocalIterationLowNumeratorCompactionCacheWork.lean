module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionDataWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Actual scan cache and initial zero-count publication. Only the two
ordinary scan/count setters are executed; no copied rows or active list
are assumed when the prefix is empty. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorCompactionProgram
open NLALocalIterationLowNumeratorCompactionData

def Protected (i : ℕ) : Prop := NLALocalIterationLowNumeratorCore.Protected i ∨ i=119140

theorem Cache.transfer {original before after : MachineState} {j q : ℕ} (h : Cache original j q before)
    (hi : ∀ i,Protected i → after.indices i=before.indices i) : Cache original j q after :=
  ⟨h.toCore.transfer (fun i hh=>hi i (Or.inl hh)),(hi _ (Or.inr rfl)).trans h.scan⟩

theorem initial_equations (s : MachineState) : ∀ a∈initialAssignments,
    (run initialAssignments s).indices (destination a)=value a (run initialAssignments s).indices :=
  NLANaturalIndexSSA.run_equations initialAssignments (by decide) s

theorem initial_index (s : MachineState) (i : ℕ) (h0 : i≠119140) (h1 : i≠119018) :
    (run initialAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp only [initialAssignments,List.mem_cons,List.not_mem_nil,or_false]
  intro a ha
  rcases ha with rfl|rfl <;> simp [destination,h0,h1,Ne.symm]

theorem initial_core {original s : MachineState} (h : Core original (original.indices 1) 0 s) :
    Core original (original.indices 1) 0 (run initialAssignments s) := by
  apply h.transfer
  intro i hi
  by_cases he : i=119018
  · subst i
    exact (initial_equations s (.literal 119018 0) (by simp [initialAssignments])).trans h.active.symm
  · apply initial_index s i ?_ he
    have hh:=NLALocalIterationLowNumeratorCore.protected_helper_banks i hi
    unfold NLALocalIterationLowNumeratorCore.Protected
      NLALocalIterationLowNumeratorInitializationData.SavedIndex
      NLALocalIterationLowNumeratorInitializationData.LayoutIndex at hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega

theorem initial_cache {original s : MachineState} (h : Core original (original.indices 1) 0 s) :
    Cache original 0 0 (run initialAssignments s) :=
  ⟨initial_core h,initial_equations s (.literal 119140 0) (by simp [initialAssignments])⟩

theorem copied_zero (original input current : MachineState) : Copied original input current 0 0 := by
  let f : Fin 0 → Fin (original.indices 1):=Fin.elim0
  refine ⟨f,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a
    exact Fin.elim0 a
  · intro a
    exact Fin.elim0 a
  · intro t
    exact Fin.elim0 t
  · intro t
    exact Fin.elim0 t
  · intro k hk
    omega
  · intro t
    exact Fin.elim0 t
  · intro t
    exact Fin.elim0 t
  · intro t
    exact Fin.elim0 t

theorem initial_prefix (original input : MachineState) (h : Core original (original.indices 1) 0 input) :
    Prefix original input 0 0 (run initialAssignments input) := by
  have hm : (run initialAssignments input).memory=input.memory:=run_memory initialAssignments input
  refine ⟨initial_cache h,Nat.zero_le _,Nat.zero_le _,copied_zero _ _ _,?_,?_,?_,?_⟩
  · intro a ha
    exact congrFun hm a
  · intro a ha
    exact congrFun hm a
  · intro i hi
    apply initial_index input i <;> unfold Outside at hi <;> omega
  · intro i hi
    exact congrFun (run_reals initialAssignments input) i

end NLALocalIterationLowNumeratorCompactionCache
end
