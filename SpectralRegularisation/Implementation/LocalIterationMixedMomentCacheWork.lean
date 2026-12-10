module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentExecutionDataWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Attributed SSA metadata equations and ordinary register frames.
Every public low metadata value is saved/restored by executed setters. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationMixedMomentProgram NLALocalIterationMixedMomentExecutionData

theorem Cache.transfer {initial before after : MachineState} {t : ℕ}
    (h : Cache initial t before) (hi : ∀ i,Protected i → after.indices i=before.indices i) : Cache initial t after :=
  ⟨(hi _ (by unfold Protected;decide)).trans h.targets,
    (hi _ (by unfold Protected;decide)).trans h.features,
    (hi _ (by unfold Protected;decide)).trans h.coefficients,
    (hi _ (by unfold Protected;decide)).trans h.moments,
    (hi _ (by unfold Protected;decide)).trans h.old_frontier,
    (hi _ (by unfold Protected;decide)).trans h.conjugate,
    (hi _ (by unfold Protected;decide)).trans h.product,
    (hi _ (by unfold Protected;decide)).trans h.pairing,
    (hi _ (by unfold Protected;decide)).trans h.frontier,
    (hi _ (by unfold Protected;decide)).trans h.counter,
    (hi _ (by unfold Protected;decide)).trans h.square,
    (hi _ (by unfold Protected;decide)).trans h.zero,
    (hi _ (by unfold Protected;decide)).trans h.one,
    (hi _ (by unfold Protected;decide)).trans h.two,
    (hi _ (by unfold Protected;decide)).trans h.bits,
    fun i hlo hhi=>(hi _ (by unfold Protected;omega)).trans (h.metadata i hlo hhi)⟩

theorem Cache.row_inputs {initial s : MachineState} {t : ℕ} (h : Cache initial t s) :
    RowInputs (initial.indices 0) (initial.indices 1) (initial.indices 15) (initial.indices 16) (initial.indices 31) t s :=
  ⟨h.targets,h.features,h.coefficients,h.moments,h.old_frontier,h.conjugate,h.product,h.pairing,
    h.counter,h.square,h.zero,h.one,h.two⟩

theorem RowInputs.transfer {n m C G B t : ℕ} {before after : MachineState}
    (h : RowInputs n m C G B t before) (hi : ∀ i,Protected i → after.indices i=before.indices i) :
    RowInputs n m C G B t after :=
  ⟨(hi _ (by unfold Protected;decide)).trans h.targets,
    (hi _ (by unfold Protected;decide)).trans h.features,
    (hi _ (by unfold Protected;decide)).trans h.coefficients,
    (hi _ (by unfold Protected;decide)).trans h.moments,
    (hi _ (by unfold Protected;decide)).trans h.frontier,
    (hi _ (by unfold Protected;decide)).trans h.conjugate,
    (hi _ (by unfold Protected;decide)).trans h.product,
    (hi _ (by unfold Protected;decide)).trans h.pairing,
    (hi _ (by unfold Protected;decide)).trans h.counter,
    (hi _ (by unfold Protected;decide)).trans h.square,
    (hi _ (by unfold Protected;decide)).trans h.zero,
    (hi _ (by unfold Protected;decide)).trans h.one,
    (hi _ (by unfold Protected;decide)).trans h.two⟩

theorem RowInputs.pc {n m C G B t pc : ℕ} {s : MachineState} (h : RowInputs n m C G B t s) :
    RowInputs n m C G B t {s with pc:=pc} := by exact {h with}

theorem assignment_protected (args : List Assignment)
    (ha : args=conjugateAssignments ∨ args=productAssignments ∨ args=pairingAssignments)
    (s : MachineState) (i : ℕ) (hi : Protected i) : (run args s).indices i=s.indices i := by
  apply run_index_outside
  rcases ha with rfl|rfl|rfl <;>
    simp [conjugateAssignments,productAssignments,pairingAssignments,destination] <;>
    unfold Protected at hi <;> omega

theorem assignment_indices (args : List Assignment)
    (ha : args=conjugateAssignments ∨ args=productAssignments ∨ args=pairingAssignments)
    (s : MachineState) (i : ℕ) (hi : 47200 ≤ i) (ho : i<116000 ∨ 116200 ≤ i) :
    (run args s).indices i=s.indices i := by
  apply run_index_outside
  rcases ha with rfl|rfl|rfl <;>
    simp [conjugateAssignments,productAssignments,pairingAssignments,destination] <;> omega

theorem initial_safe : NLANaturalIndexSSA.Safe initialAssignments := by decide

theorem initial_low (s : MachineState) (i : ℕ) (hi : i<116000) :
    (run initialAssignments s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ a∈initialAssignments,116000 ≤ destination a := by decide
  intro a ha he
  have h:=hd a ha
  omega

theorem initial_equations (s : MachineState) : ∀ a∈initialAssignments,
    (run initialAssignments s).indices (destination a)=
      NLANaturalIndexCode.value a (run initialAssignments s).indices :=
  NLANaturalIndexSSA.run_equations initialAssignments initial_safe s

theorem initial_zero (s : MachineState) : (run initialAssignments s).indices 116090=0 :=
  initial_equations s (.literal 116090 0) (by simp [initialAssignments])

theorem initial_copy (s : MachineState) (target source : ℕ)
    (ha : Assignment.add target source 116090∈initialAssignments) (hs : source<116000) :
    (run initialAssignments s).indices target=s.indices source := by
  have h:=initial_equations s (.add target source 116090) ha
  change (run initialAssignments s).indices target=
    (run initialAssignments s).indices source+(run initialAssignments s).indices 116090 at h
  rwa [initial_low s source hs,initial_zero,Nat.add_zero] at h

theorem return_safe : NLANaturalIndexSSA.Safe returnAssignments := by decide

theorem return_equations (s : MachineState) : ∀ a∈returnAssignments,
    (run returnAssignments s).indices (destination a)=
      NLANaturalIndexCode.value a (run returnAssignments s).indices :=
  NLANaturalIndexSSA.run_equations returnAssignments return_safe s

theorem return_high (s : MachineState) (i : ℕ) (hi : 116000 ≤ i) :
    (run returnAssignments s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ a∈returnAssignments,destination a<116000 := by decide
  intro a ha he
  have h:=hd a ha
  omega

theorem return_copy (s : MachineState) (target source : ℕ)
    (ha : Assignment.add target source 116090∈returnAssignments)
    (hs : 116000 ≤ source) (hZero : s.indices 116090=0) :
    (run returnAssignments s).indices target=s.indices source := by
  have h:=return_equations s (.add target source 116090) ha
  change (run returnAssignments s).indices target=
    (run returnAssignments s).indices source+(run returnAssignments s).indices 116090 at h
  rwa [return_high s source hs,return_high s 116090 (by decide),hZero,Nat.add_zero] at h

theorem return_values {initial s : MachineState} {t : ℕ} (h : Cache initial t s) :
    (run returnAssignments s).indices 0=initial.indices 0 ∧
    (run returnAssignments s).indices 1=initial.indices 1 ∧
    (run returnAssignments s).indices 15=initial.indices 31 ∧
    (run returnAssignments s).indices 31=finalEnd (initial.indices 0) (initial.indices 1) (initial.indices 31) ∧
    (run returnAssignments s).indices 4500=initial.indices 4500 :=
  ⟨(return_copy s 0 116000 (by simp [returnAssignments]) (by decide) h.zero).trans h.targets,
    (return_copy s 1 116001 (by simp [returnAssignments]) (by decide) h.zero).trans h.features,
    (return_copy s 15 116004 (by simp [returnAssignments]) (by decide) h.zero).trans h.old_frontier,
    (return_copy s 31 116015 (by simp [returnAssignments]) (by decide) h.zero).trans h.frontier,
    (return_copy s 4500 116048 (by simp [returnAssignments]) (by decide) h.zero).trans h.bits⟩

theorem return_metadata {initial s : MachineState} {t : ℕ} (h : Cache initial t s)
    (i : ℕ) (hlo : 18 ≤ i) (hhi : i ≤ 35) (hn : i≠31) :
    (run returnAssignments s).indices i=initial.indices i := by
  have hMem : Assignment.add i (116030+(i-18)) 116090∈returnAssignments := by
    interval_cases i <;> simp_all [returnAssignments]
  exact (return_copy s i (116030+(i-18)) hMem (by omega) h.zero).trans (h.metadata i hlo hhi)

end NLALocalIterationMixedMomentCache
end
