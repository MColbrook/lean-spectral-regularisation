module

public import SpectralRegularisation.Implementation.RootSeedFlatVectorCacheWork

@[expose] public section

/-! Exact literal/scalar states, full arena frames and executed ordinary
SSA stages. No metadata preservation is delegated to an execution oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedFlatVectorState
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedFlatVectorProgram
  NLARootSeedFlatVectorCache

def StableIndex (i : ℕ) : Prop :=
  90000 ≤ i ∧ (i < 104000 ∨ 105000 ≤ i) ∧ i ≠ 91092 ∧ i ≠ 91093

structure Frame (lower upper : ℕ) (initial final : MachineState) : Prop where
  memory : ∀ a,a < lower ∨ upper ≤ a → final.memory a=initial.memory a
  indices : ∀ i,StableIndex i → final.indices i=initial.indices i
  reals : ∀ i,79 ≤ i → i ≠ 106150 → final.registers i=initial.registers i

theorem Frame.trans {lower upper : ℕ} {initial middle final : MachineState}
    (h : Frame lower upper initial middle) (k : Frame lower upper middle final) :
    Frame lower upper initial final :=
  ⟨fun a ha => (k.memory a ha).trans (h.memory a ha),
    fun i hi => (k.indices i hi).trans (h.indices i hi),
    fun i hi he => (k.reals i hi he).trans (h.reals i hi he)⟩

def literalState (s : MachineState) : MachineState :=
  {s with
    pc:=3
    registers:=Function.update (Function.update s.registers 8 1) 9 0
    indices:=Function.update s.indices 16 (s.indices 104550+s.indices 104590)}

def scalarState (s : MachineState) : MachineState :=
  {s with
    pc:=1
    registers:=Function.update s.registers 106150 (s.registers 70*s.registers 78)}

theorem literal_execute (s : MachineState) :
    execute literalProgram 3 {s with pc:=0}=some (literalState s) := by
  simp [execute,step,literalProgram,literalState]

theorem literal_halted (s : MachineState) : Halted literalProgram (literalState s) := by
  rfl

theorem literal_cache {initial s : MachineState} (h : Cache initial s) : Cache initial (literalState s) := by
  apply h.transfer
  intro i hi
  have hb:=protected_bound i hi
  simp [literalState,Function.update_of_ne (by omega : i ≠ 16)]

theorem literal_frame (lower upper : ℕ) (s : MachineState) : Frame lower upper s (literalState s) := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro i hi
    simp [literalState,Function.update_of_ne (by unfold StableIndex at hi;omega : i ≠ 16)]
  · intro i hi _
    simp [literalState,Function.update_of_ne (by omega : i ≠ 9),Function.update_of_ne (by omega : i ≠ 8)]

theorem literal_values {initial s : MachineState} (h : Cache initial s) :
    (literalState s).indices 16=initial.indices 31 ∧
    (literalState s).registers 8=1 ∧ (literalState s).registers 9=0 := by
  simp [literalState,h.source,h.zero]

theorem scalar_execute (s : MachineState) :
    execute scalarProgram 1 {s with pc:=0}=some (scalarState s) := by
  simp [execute,step,scalarProgram,scalarState]

theorem scalar_halted (s : MachineState) : Halted scalarProgram (scalarState s) := by rfl

theorem scalar_cache {initial s : MachineState} (h : Cache initial s) : Cache initial (scalarState s) :=
  h.transfer (fun _ _ => rfl)

theorem scalar_frame (lower upper : ℕ) (s : MachineState) : Frame lower upper s (scalarState s) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro i _ hi
  exact Function.update_of_ne hi _ _

theorem ssa_frame (lower upper : ℕ) (args : List Assignment) (s : MachineState)
    (ha : args ∈ [saveAssignments,normAssignments,restoreAssignments]) : Frame lower upper s (run args s) := by
  have hw : ∀ a,a ∈ args → ¬StableIndex (destination a) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> unfold StableIndex <;> decide
  refine ⟨fun a _ => congrFun (run_memory args s) a,?_,fun i _ _ => congrFun (run_reals args s) i⟩
  intro i hi
  apply run_index_outside
  intro a ha he
  exact hw a ha (he ▸ hi)

theorem norm_values {initial s : MachineState} (h : Cache initial s) :
    (run normAssignments s).indices 59000=initial.indices 0 ∧
    (run normAssignments s).indices 59001=initial.indices 31 ∧
    (run normAssignments s).indices 59002=1 ∧
    (run normAssignments s).indices 59600=initial.indices 31+2*initial.indices 0 := by
  simp [normAssignments,run,applyAssignment,destination,value,h.zero,h.one,h.count,h.source,h.output]

theorem restore_safe : NLANaturalIndexSSA.Safe restoreAssignments := by decide

theorem restore_bound : restoreAssignments.all (fun a => decide (destination a < 104000))=true := by decide

theorem restore_high (s : MachineState) (i : ℕ) (hi : 104000 ≤ i) :
    (run restoreAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hb : destination a < 104000 := of_decide_eq_true ((List.all_eq_true.mp restore_bound) a ha)
  omega

theorem restore_copy (s : MachineState) (d source : ℕ)
    (hm : Assignment.add d source 104590 ∈ restoreAssignments)
    (hs : 104000 ≤ source) (hz : s.indices 104590=0) :
    (run restoreAssignments s).indices d=s.indices source := by
  have he:=NLANaturalIndexSSA.run_equations restoreAssignments restore_safe s (.add d source 104590) hm
  change (run restoreAssignments s).indices d=(run restoreAssignments s).indices source+
    (run restoreAssignments s).indices 104590 at he
  rw [restore_high s source hs,restore_high s 104590 (by decide),hz,Nat.add_zero] at he
  exact he

theorem restore_values (initial s : MachineState) (h : Cache initial s) :
    (run restoreAssignments s).indices 0=initial.indices 0 ∧
    (run restoreAssignments s).indices 4500=initial.indices 4500 ∧
    (run restoreAssignments s).indices 31=initial.indices 31+4*initial.indices 0 ∧
    (run restoreAssignments s).indices 91092=initial.indices 31+2*initial.indices 0 ∧
    (run restoreAssignments s).indices 91093=initial.indices 31+4*initial.indices 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero).trans h.count
  · exact (restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero).trans h.precision
  · exact (restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero).trans h.frontier
  · exact (restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero).trans h.output
  · exact (restore_copy s _ _ (by simp [restoreAssignments]) (by decide) h.zero).trans h.frontier

theorem restore_metadata (initial s : MachineState) (h : Cache initial s)
    (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 35) (h31 : i ≠ 31) :
    (run restoreAssignments s).indices i=initial.indices i := by
  apply Eq.trans _ (h.metadata i hi hj)
  apply restore_copy s i (104500+i) _ (by omega) h.zero
  interval_cases i <;> first | omega | simp [restoreAssignments]

end NLARootSeedFlatVectorState
end
