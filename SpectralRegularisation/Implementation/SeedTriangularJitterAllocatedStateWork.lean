module

public import SpectralRegularisation.Implementation.SeedTriangularJitterAllocatedSaveWork
public import SpectralRegularisation.Implementation.SeedEigenvectorDirectStateWork

@[expose] public section

/-! Cache and metadata facts for the executed second-diagonal-jitter allocator. No matrix
entries or execution history are supplied as hypotheses. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularJitterAllocatedState
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
  NLASeedTriangularJitterAllocatedProgram NLASeedTriangularJitterAllocatedSave

def CacheIndex (i : ℕ) : Prop := 100000 ≤ i ∧ (i < 100100 ∨ 100193 ≤ i)

structure Cache (initial current : MachineState) : Prop where
  n : current.indices 100000=initial.indices 0
  base : current.indices 100001=initial.indices 31
  source : current.indices 100002=initial.indices 91065
  wordCount : current.indices 100004=2*(initial.indices 0*initial.indices 0)
  nodeWords : current.indices 100005=2*initial.indices 0
  values : current.indices 100006=initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0
  frontier : current.indices 100007=initial.indices 31+2*(initial.indices 0*initial.indices 0)+4*initial.indices 0
  stride : current.indices 100008=initial.indices 0+1
  zero : current.indices 100090=0
  backup0 : current.indices 100500=initial.indices 0
  backup4500 : current.indices 100545=initial.indices 4500
  metadata : ∀ i,15 ≤ i → i ≤ 35 → current.indices (100500+i)=initial.indices i

theorem Cache.transfer {initial current final : MachineState} (h : Cache initial current)
    (hf : ∀ i,CacheIndex i → final.indices i=current.indices i) : Cache initial final := by
  refine ⟨(hf _ (by dsimp [CacheIndex];decide)).trans h.n,(hf _ (by dsimp [CacheIndex];decide)).trans h.base,
    (hf _ (by dsimp [CacheIndex];decide)).trans h.source,(hf _ (by dsimp [CacheIndex];decide)).trans h.wordCount,
    (hf _ (by dsimp [CacheIndex];decide)).trans h.nodeWords,(hf _ (by dsimp [CacheIndex];decide)).trans h.values,
    (hf _ (by dsimp [CacheIndex];decide)).trans h.frontier,(hf _ (by dsimp [CacheIndex];decide)).trans h.stride,
    (hf _ (by dsimp [CacheIndex];decide)).trans h.zero,(hf _ (by dsimp [CacheIndex];decide)).trans h.backup0,
    (hf _ (by dsimp [CacheIndex];decide)).trans h.backup4500,?_⟩
  intro i hi hj
  exact (hf _ (by dsimp [CacheIndex];omega)).trans (h.metadata i hi hj)

theorem Cache.pc_transfer {initial current : MachineState} (h : Cache initial current)
    (inputPC outputPC : ℕ) : Cache {initial with pc:=inputPC} {current with pc:=outputPC} :=
  ⟨h.n,h.base,h.source,h.wordCount,h.nodeWords,h.values,h.frontier,h.stride,h.zero,h.backup0,h.backup4500,h.metadata⟩

theorem cache_saved (initial : MachineState) : Cache initial (run saveAssignments initial) := by
  obtain ⟨hn,hbase,hsrc,hwords,hnodes,hvals,hfront,hstride⟩:=save_values initial
  refine ⟨hn,hbase,hsrc,hwords,hnodes,hvals,hfront,hstride,save_zero initial,?_,?_,save_metadata initial⟩
  · exact save_copy initial _ _ (by simp [saveAssignments]) (by omega)
  · exact save_copy initial _ _ (by simp [saveAssignments]) (by omega)

theorem copy_index_frame (s : MachineState) (i : ℕ) (h0 : i≠0) (h15 : i≠15) (h16 : i≠16) :
    (run copyAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [copyAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl <;> simp [destination] <;> omega

theorem gather_index_frame (s : MachineState) (i : ℕ)
    (h0 : i≠0) (h16 : i≠16) (h17 : i≠17) (h20 : i≠20) :
    (run gatherAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [gatherAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl <;> simp [destination] <;> omega

theorem cache_copy {initial current : MachineState} (h : Cache initial current) :
    Cache initial (run copyAssignments current) :=
  h.transfer (fun i hi=>copy_index_frame current i (by have := hi.1;omega)
    (by have := hi.1;omega) (by have := hi.1;omega))

theorem cache_gather {initial current : MachineState} (h : Cache initial current) :
    Cache initial (run gatherAssignments current) :=
  h.transfer (fun i hi=>gather_index_frame current i (by have := hi.1;omega)
    (by have := hi.1;omega) (by have := hi.1;omega) (by have := hi.1;omega))

theorem copy_abi {initial current : MachineState} (h : Cache initial current) :
    (run copyAssignments current).indices 0=2*(initial.indices 0*initial.indices 0) ∧
    (run copyAssignments current).indices 15=initial.indices 91065 ∧
    (run copyAssignments current).indices 16=initial.indices 31 := by
  simp [copyAssignments,run,applyAssignment,destination,value,h.wordCount,h.source,h.base,h.zero]

theorem gather_abi {initial current : MachineState} (h : Cache initial current) :
    (run gatherAssignments current).indices 0=initial.indices 0 ∧
    (run gatherAssignments current).indices 16=initial.indices 31 ∧
    (run gatherAssignments current).indices 17=initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0 ∧
    (run gatherAssignments current).indices 20=initial.indices 0+1 := by
  simp [gatherAssignments,run,applyAssignment,destination,value,h.n,h.base,h.values,h.stride,h.zero]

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

theorem restore_values {initial current : MachineState} (h : Cache initial current) :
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

theorem cache_restore {initial current : MachineState} (h : Cache initial current) :
    Cache initial (run restoreAssignments current) :=
  h.transfer (fun i hi=>restore_index_frame current i (by have := hi.1;omega) (by have := hi.1;omega) (Or.inr (by have := hi.1;omega)))

theorem publish_index_frame (s : MachineState) (i : ℕ)
    (h31 : i ≠ 31) (hF : i ≠ 91080) (hfront : i ≠ 91081) :
    (run publishAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [publishAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl <;> simp [destination] <;> omega

theorem publish_values {initial current : MachineState} (h : Cache initial current) :
    (run publishAssignments current).indices 31=initial.indices 31+2*(initial.indices 0*initial.indices 0)+4*initial.indices 0 ∧
    (run publishAssignments current).indices 91080=initial.indices 31 ∧
    (run publishAssignments current).indices 91081=initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0 := by
  simp [publishAssignments,run,applyAssignment,destination,value,h.frontier,h.base,h.values,h.zero]

end NLASeedTriangularJitterAllocatedState
end
