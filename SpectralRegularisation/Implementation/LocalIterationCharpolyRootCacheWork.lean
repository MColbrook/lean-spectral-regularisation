module

public import SpectralRegularisation.Implementation.LocalIterationCharpolyRootProgramWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Executed metadata cache and ABI transport for the fixed local charpoly/root
pipeline. The cache contains only words of the actual initial machine state. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCharpolyRootCache
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
  NLALocalIterationStoredReference NLALocalIterationCharpolyRootProgram

def CacheIndex (i : ℕ) : Prop :=
  96000 ≤ i ∧ i < 96100 ∧ i ≠ 96080 ∧ i ≠ 96081 ∧ i ≠ 96082 ∧ i ≠ 96083

structure Cache (initial current : MachineState) : Prop where
  dimension : current.indices 96000=order initial
  width : current.indices 96001=width initial
  metadata : ∀ i,15 ≤ i → i ≤ 30 → current.indices (96000+i)=initial.indices i
  old_frontier : current.indices 96031=frontier initial
  precision : current.indices 96045=bits initial
  zero : current.indices 96090=0

theorem Cache.transfer {initial current final : MachineState} (h : Cache initial current)
    (hf : ∀ i,CacheIndex i → final.indices i=current.indices i) : Cache initial final := by
  refine ⟨(hf _ (by dsimp [CacheIndex];decide)).trans h.dimension,
    (hf _ (by dsimp [CacheIndex];decide)).trans h.width,?_,
    (hf _ (by dsimp [CacheIndex];decide)).trans h.old_frontier,
    (hf _ (by dsimp [CacheIndex];decide)).trans h.precision,
    (hf _ (by dsimp [CacheIndex];decide)).trans h.zero⟩
  intro i hi hj
  exact (hf _ (by dsimp [CacheIndex];omega)).trans (h.metadata i hi hj)

theorem Cache.pc_transfer {initial current : MachineState} (h : Cache initial current)
    (inputPC outputPC : ℕ) : Cache {initial with pc:=inputPC} {current with pc:=outputPC} :=
  ⟨h.dimension,h.width,h.metadata,h.old_frontier,h.precision,h.zero⟩

theorem Cache.input_transfer {initial current : MachineState} (h : Cache initial current)
    (other : MachineState) (hi : other.indices=initial.indices) : Cache other current := by
  refine ⟨?_,?_,?_,?_,?_,h.zero⟩
  · simpa only [order,hi] using h.dimension
  · simpa only [NLALocalIterationStoredReference.width,hi] using h.width
  · intro i h15 h30
    simpa only [hi] using h.metadata i h15 h30
  · simpa only [NLALocalIterationStoredReference.frontier,hi] using h.old_frontier
  · simpa only [bits,hi] using h.precision

theorem save_safe : Safe saveAssignments := by decide

theorem save_equations (s : MachineState) :
    ∀ a ∈ saveAssignments,
      (run saveAssignments s).indices (destination a)=value a (run saveAssignments s).indices :=
  run_equations saveAssignments save_safe s

theorem save_low_frame (s : MachineState) (i : ℕ) (hi : i < 47600) :
    (run saveAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [saveAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [destination] <;> omega

theorem save_zero (s : MachineState) : (run saveAssignments s).indices 96090=0 := by
  simpa only [destination,value] using save_equations s (.literal 96090 0) (by simp [saveAssignments])

theorem save_copy (s : MachineState) (d i : ℕ)
    (hmem : Assignment.add d i 96090 ∈ saveAssignments) (hi : i < 47600) :
    (run saveAssignments s).indices d=s.indices i := by
  have h:=save_equations s (.add d i 96090) hmem
  simpa only [destination,value,save_low_frame s i hi,save_zero,Nat.add_zero] using h

theorem save_cache (s : MachineState) : Cache s (run saveAssignments s) := by
  refine ⟨save_copy s _ _ (by simp [saveAssignments]) (by decide),
    save_copy s _ _ (by simp [saveAssignments]) (by decide),?_,
    save_copy s _ _ (by simp [saveAssignments]) (by decide),
    save_copy s _ _ (by simp [saveAssignments]) (by decide),save_zero s⟩
  intro i hi hj
  interval_cases i <;> exact save_copy s _ _ (by simp [saveAssignments]) (by decide)

theorem save_abi (s : MachineState) :
    (run saveAssignments s).indices 47600=order s ∧
    (run saveAssignments s).indices 47601=width s ∧
    (run saveAssignments s).indices 47602=s.indices 15 ∧
    (run saveAssignments s).indices 47603=s.indices 16 ∧
    (run saveAssignments s).indices 47604=s.indices 17 ∧
    (run saveAssignments s).indices 47605=s.indices 18 ∧
    (run saveAssignments s).indices 47606=frontier s := by
  have h:=save_cache s
  have equation (d i : ℕ) (hm : Assignment.add d i 96090 ∈ saveAssignments) :
      (run saveAssignments s).indices d=(run saveAssignments s).indices i := by
    simpa only [destination,value,h.zero,Nat.add_zero] using save_equations s (.add d i 96090) hm
  exact ⟨(equation _ _ (by simp [saveAssignments])).trans h.dimension,
    (equation _ _ (by simp [saveAssignments])).trans h.width,
    (equation _ _ (by simp [saveAssignments])).trans (h.metadata 15 (by decide) (by decide)),
    (equation _ _ (by simp [saveAssignments])).trans (h.metadata 16 (by decide) (by decide)),
    (equation _ _ (by simp [saveAssignments])).trans (h.metadata 17 (by decide) (by decide)),
    (equation _ _ (by simp [saveAssignments])).trans (h.metadata 18 (by decide) (by decide)),
    (equation _ _ (by simp [saveAssignments])).trans h.old_frontier⟩

theorem save_high_frame (s : MachineState) (i : ℕ) (hi : 49200 ≤ i)
    (hout : i < 96000 ∨ 96100 ≤ i) : (run saveAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [saveAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [destination] <;> omega

theorem rootSetup_high_frame (s : MachineState) (i : ℕ) (hi : 49200 ≤ i)
    (h80 : i ≠ 96080) (h82 : i ≠ 96082) :
    (run rootSetupAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [rootSetupAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

theorem rootSetup_cache {initial s : MachineState} (h : Cache initial s) :
    Cache initial (run rootSetupAssignments s) :=
  h.transfer (fun i hi=>rootSetup_high_frame s i (by have:=hi.1;omega) hi.2.2.1 hi.2.2.2.2.1)

theorem rootSetup_values {initial s : MachineState} (h : Cache initial s) :
    (run rootSetupAssignments s).indices 96080=s.indices 15 ∧
    (run rootSetupAssignments s).indices 96082=s.indices 16 ∧
    (run rootSetupAssignments s).indices 0=order initial ∧
    (run rootSetupAssignments s).indices 26=s.indices 15 ∧
    (run rootSetupAssignments s).indices 31=s.indices 16 ∧
    (run rootSetupAssignments s).indices 4500=bits initial := by
  simp [rootSetupAssignments,run,applyAssignment,destination,value,h.zero,h.dimension,h.precision]

theorem restore_values {initial s : MachineState} (h : Cache initial s) :
    (run restoreAssignments s).indices 0=order initial ∧
    (run restoreAssignments s).indices 1=width initial ∧
    (run restoreAssignments s).indices 4500=bits initial ∧
    (run restoreAssignments s).indices 96081=s.indices 91051 ∧
    (run restoreAssignments s).indices 96083=s.indices 31 := by
  simp [restoreAssignments,run,applyAssignment,destination,value,h.zero,h.dimension,h.width,h.precision]

theorem restore_metadata {initial s : MachineState} (h : Cache initial s)
    (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 30) :
    (run restoreAssignments s).indices i=initial.indices i := by
  have hCopy : (run restoreAssignments s).indices i=s.indices (96000+i) := by
    interval_cases i <;> simp [restoreAssignments,run,applyAssignment,destination,value,h.zero]
  exact hCopy.trans (h.metadata i hi hj)

theorem restore_high_frame (s : MachineState) (i : ℕ) (hi : 49200 ≤ i)
    (h81 : i ≠ 96081) (h83 : i ≠ 96083) :
    (run restoreAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [restoreAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [destination] <;> omega

theorem restore_frontier (s : MachineState) : (run restoreAssignments s).indices 31=s.indices 31 := by
  apply run_index_outside
  intro a ha
  simp only [restoreAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [destination] <;> decide

/-- Generic list composition of charged executions; no concrete code is reduced. -/
theorem chain_append {left right : List Program} {initial middle final : MachineState} {a b : ℕ}
    (hLeft : NLAUniformMatrixScheduler.ChainExecution left initial a middle)
    (hRight : NLAUniformMatrixScheduler.ChainExecution right middle b final) :
    NLAUniformMatrixScheduler.ChainExecution (left++right) initial (a+b) final := by
  induction hLeft generalizing final b with
  | nil s => simpa only [List.nil_append,Nat.zero_add] using hRight
  | cons source rest input stage output ticks tailTicks first halted tail ih =>
    simpa only [List.cons_append,Nat.add_assoc] using
      NLAUniformMatrixScheduler.ChainExecution.cons source (rest++right) input stage final ticks
        (tailTicks+b) first halted (ih hRight)

end NLALocalIterationCharpolyRootCache
end

