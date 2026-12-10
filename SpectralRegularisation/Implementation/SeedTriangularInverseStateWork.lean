module

public import SpectralRegularisation.Implementation.SeedTriangularInverseSaveWork
public import SpectralRegularisation.Implementation.SeedEigenvectorDirectStateWork

@[expose] public section

/-! Persistent cache, ABI and restored metadata for one fixed inverse kernel. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularInverseState
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
  NLASeedTriangularInverseProgram NLASeedTriangularInverseSave

def CacheIndex (i : ℕ) : Prop := 100000 ≤ i ∧ i < 101000

structure Cache (q R : ℕ) (initial current : MachineState) : Prop where
  n : current.indices 100000=initial.indices 0
  source : current.indices 100001=initial.indices 91082
  base : current.indices 100002=initial.indices 31
  output : current.indices 100003=initial.indices 31
  outputEnd : current.indices 100005=initial.indices 31+2*(initial.indices 0*initial.indices 0)
  frontier : current.indices 100006=initial.indices 31+2*(initial.indices 0*initial.indices 0)+
    NLARootSeedInverseWorkspace.workspaceCoefficient q R*(initial.indices 0+1)^2
  wordCount : current.indices 100009=2*(initial.indices 0*initial.indices 0)
  zero : current.indices 100090=0
  backup0 : current.indices 100500=initial.indices 0
  backup4500 : current.indices 100545=initial.indices 4500
  metadata : ∀ i,15 ≤ i → i ≤ 35 → current.indices (100500+i)=initial.indices i

theorem Cache.transfer {q R : ℕ} {initial current final : MachineState} (h : Cache q R initial current)
    (hf : ∀ i,CacheIndex i → final.indices i=current.indices i) : Cache q R initial final := by
  refine ⟨(hf _ (by dsimp [CacheIndex];decide)).trans h.n,(hf _ (by dsimp [CacheIndex];decide)).trans h.source,
    (hf _ (by dsimp [CacheIndex];decide)).trans h.base,(hf _ (by dsimp [CacheIndex];decide)).trans h.output,
    (hf _ (by dsimp [CacheIndex];decide)).trans h.outputEnd,(hf _ (by dsimp [CacheIndex];decide)).trans h.frontier,
    (hf _ (by dsimp [CacheIndex];decide)).trans h.wordCount,(hf _ (by dsimp [CacheIndex];decide)).trans h.zero,
    (hf _ (by dsimp [CacheIndex];decide)).trans h.backup0,(hf _ (by dsimp [CacheIndex];decide)).trans h.backup4500,?_⟩
  intro i hi hj
  exact (hf _ (by dsimp [CacheIndex];omega)).trans (h.metadata i hi hj)

theorem Cache.pc_transfer {q R : ℕ} {initial current : MachineState} (h : Cache q R initial current)
    (inputPC outputPC : ℕ) : Cache q R {initial with pc:=inputPC} {current with pc:=outputPC} :=
  ⟨h.n,h.source,h.base,h.output,h.outputEnd,h.frontier,h.wordCount,h.zero,h.backup0,h.backup4500,h.metadata⟩

theorem cache_saved (q R : ℕ) (initial : MachineState) : Cache q R initial (run (saveAssignments q R) initial) := by
  obtain ⟨hn,hsource,hbase,hout,hend,hfront,hwords⟩:=save_values q R initial
  refine ⟨hn,hsource,hbase,hout,hend,hfront,hwords,save_zero q R initial,?_,?_,save_metadata q R initial⟩
  · exact save_copy q R initial _ _ (by simp [saveAssignments]) (by omega)
  · exact save_copy q R initial _ _ (by simp [saveAssignments]) (by omega)

theorem abi_index_frame (s : MachineState) (i : ℕ) (hi : 1303 ≤ i) :
    (run abiAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [abiAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl <;> simp [destination] <;> omega

theorem cache_abi {q R : ℕ} {initial current : MachineState} (h : Cache q R initial current) :
    Cache q R initial (run abiAssignments current) :=
  h.transfer (fun i hi=>abi_index_frame current i (by have := hi.1;omega))

theorem abi_values {q R : ℕ} {initial current : MachineState} (h : Cache q R initial current) :
    (run abiAssignments current).indices 1300=initial.indices 0 ∧
    (run abiAssignments current).indices 1301=initial.indices 91082 ∧
    (run abiAssignments current).indices 1302=initial.indices 31 := by
  simp [abiAssignments,run,applyAssignment,destination,value,h.n,h.source,h.output,h.zero]

theorem restore_destination_bounds :
    restoreAssignments.all (fun a=>decide (destination a=0 ∨ destination a=4500 ∨
      (15 ≤ destination a ∧ destination a ≤ 35)))=true := by decide

theorem restore_index_frame (s : MachineState) (i : ℕ)
    (h0 : i ≠ 0) (h4500 : i ≠ 4500) (hi : i < 15 ∨ 35 < i) :
    (run restoreAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hb : destination a=0 ∨ destination a=4500 ∨
      (15 ≤ destination a ∧ destination a ≤ 35) :=
    of_decide_eq_true ((List.all_eq_true.mp restore_destination_bounds) a ha)
  omega

theorem restore_copy (s : MachineState) (d source : ℕ)
    (hm : Assignment.add d source 100090 ∈ restoreAssignments) (hs : 100000 ≤ source)
    (hz : s.indices 100090=0) :
    (run restoreAssignments s).indices d=s.indices source := by
  have he:=run_equations restoreAssignments restore_safe s (.add d source 100090) hm
  change (run restoreAssignments s).indices d=
    (run restoreAssignments s).indices source+(run restoreAssignments s).indices 100090 at he
  rw [restore_index_frame s source (by omega) (by omega) (Or.inr (by omega)),
    restore_index_frame s 100090 (by omega) (by omega) (Or.inr (by omega)),hz,Nat.add_zero] at he
  exact he

theorem restore_values {q R : ℕ} {initial current : MachineState} (h : Cache q R initial current) :
    (run restoreAssignments current).indices 0=initial.indices 0 ∧
    (run restoreAssignments current).indices 4500=initial.indices 4500 ∧
    (∀ i,15 ≤ i → i ≤ 35 → (run restoreAssignments current).indices i=initial.indices i) := by
  refine ⟨?_,?_,?_⟩
  · exact (restore_copy current 0 100500 (by simp [restoreAssignments]) (by omega) h.zero).trans h.backup0
  · exact (restore_copy current 4500 100545 (by simp [restoreAssignments]) (by omega) h.zero).trans h.backup4500
  · intro i hi hj
    have hm : Assignment.add i (100500+i) 100090 ∈ restoreAssignments := by
      interval_cases i <;> simp [restoreAssignments,List.range_succ]
    exact (restore_copy current i (100500+i) hm (by omega) h.zero).trans (h.metadata i hi hj)

theorem cache_restore {q R : ℕ} {initial current : MachineState} (h : Cache q R initial current) :
    Cache q R initial (run restoreAssignments current) :=
  h.transfer (fun i hi=>restore_index_frame current i (by have := hi.1;omega)
    (by have := hi.1;omega) (Or.inr (by have := hi.1;omega)))

theorem publish_index_frame (s : MachineState) (i : ℕ) (h31 : i≠31) (hV : i≠91083) :
    (run publishAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [publishAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl <;> simp [destination] <;> omega

theorem publish_values {q R : ℕ} {initial current : MachineState} (h : Cache q R initial current) :
    (run publishAssignments current).indices 31=initial.indices 31+2*(initial.indices 0*initial.indices 0)+
      NLARootSeedInverseWorkspace.workspaceCoefficient q R*(initial.indices 0+1)^2 ∧
    (run publishAssignments current).indices 91083=initial.indices 31 := by
  simp [publishAssignments,run,applyAssignment,destination,value,h.frontier,h.output,h.zero]

end NLASeedTriangularInverseState
end
