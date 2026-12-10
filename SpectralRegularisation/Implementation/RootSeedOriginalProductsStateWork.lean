module

public import SpectralRegularisation.Implementation.RootSeedOriginalProductsProgramWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Cached metadata and fresh-buffer addresses for the actual six products.
The cache and allocation are produced by the fixed initial SSA stages. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedOriginalProductsState
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARootSeedOriginalProductsProgram

structure Cache (initial current : MachineState) : Prop where
  values : ∀ i,i∈savedIndices → current.indices (cacheRegister i)=initial.indices i
  zero : current.indices 102090=0
  two : current.indices 102091=2

structure Storage (n base : ℕ) (s : MachineState) : Prop where
  ru : s.indices 102110=base
  x : s.indices 102111=base+2*(n*n)
  wl : s.indices 102112=base+4*(n*n)
  y : s.indices 102113=base+6*(n*n)
  intermediate : s.indices 102114=base+8*(n*n)
  b : s.indices 102115=base+10*(n*n)
  frontier : s.indices 102116=base+12*(n*n)

theorem Cache.transfer {initial current final : MachineState} (h : Cache initial current)
    (hf : ∀ i,102000 ≤ i → final.indices i=current.indices i) : Cache initial final := by
  refine ⟨?_,(hf 102090 (by decide)).trans h.zero,(hf 102091 (by decide)).trans h.two⟩
  intro i hi
  have hbound : 102000 ≤ cacheRegister i := by unfold cacheRegister;split_ifs <;> omega
  exact (hf _ hbound).trans (h.values i hi)

theorem Storage.transfer {n base : ℕ} {current final : MachineState} (h : Storage n base current)
    (hf : ∀ i,102000 ≤ i → final.indices i=current.indices i) : Storage n base final := by
  exact ⟨(hf _ (by decide)).trans h.ru,(hf _ (by decide)).trans h.x,
    (hf _ (by decide)).trans h.wl,(hf _ (by decide)).trans h.y,
    (hf _ (by decide)).trans h.intermediate,(hf _ (by decide)).trans h.b,
    (hf _ (by decide)).trans h.frontier⟩

theorem saved_cache (initial : MachineState) : Cache initial (run saveAssignments initial) :=
  ⟨NLARootSeedOriginalProductsProgram.saved_cache initial,(saved_constants initial).1,(saved_constants initial).2⟩

theorem cache_storage {initial current : MachineState} (h : Cache initial current) :
    Cache initial (run storageAssignments current) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hb : ∀ j,j∈savedIndices → cacheRegister j < 102100 := by decide
    exact (storage_index_frame current _ (Or.inl (hb i hi))).trans (h.values i hi)
  · exact (storage_index_frame current 102090 (Or.inl (by decide))).trans h.zero
  · exact (storage_index_frame current 102091 (Or.inl (by decide))).trans h.two

theorem stored_allocation {initial current : MachineState} (h : Cache initial current) :
    Storage (initial.indices 0) (initial.indices 31) (run storageAssignments current) := by
  have hn : current.indices 102000=initial.indices 0 := h.values 0 (by decide)
  have hb : current.indices 102031=initial.indices 31 := h.values 31 (by decide)
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := storage_values current _ _ hn hb h.zero h.two
  exact ⟨h1,h2,h3,h4,h5,h6,h7⟩

theorem setup_execution (initial : MachineState) :
    ∃ final,ChainExecution [program saveAssignments,program storageAssignments] initial 36 final ∧
      Cache initial final ∧ Storage (initial.indices 0) (initial.indices 31) final ∧
      (∀ i,47200 ≤ i → i < 102000 ∨ 103000 ≤ i → final.indices i=initial.indices i) ∧
      final.memory=initial.memory ∧ final.registers=initial.registers := by
  let saved := run saveAssignments {initial with pc:=0}
  let final := run storageAssignments {saved with pc:=0}
  have hs := program_correct saveAssignments {initial with pc:=0} rfl
  have ht := program_correct storageAssignments {saved with pc:=0} rfl
  have hSave : execute (program saveAssignments) 25 {initial with pc:=0}=some saved := by
    simpa only [assignment_lengths.1] using hs.1
  have hStore : execute (program storageAssignments) 9 {saved with pc:=0}=some final := by
    simpa only [assignment_lengths.2.1] using ht.1
  have hCache : Cache initial saved := by
    have h := saved_cache {initial with pc:=0}
    exact ⟨h.values,h.zero,h.two⟩
  have hReset : Cache initial {saved with pc:=0} := hCache.transfer (fun _ _ => rfl)
  refine ⟨final,?_,cache_storage hReset,stored_allocation hReset,?_,?_,?_⟩
  · exact .cons _ _ initial saved final 25 _ hSave hs.2.1
      (.cons _ [] saved final final 9 0 hStore ht.2.1 (.nil final))
  · intro i hi hout
    exact (storage_index_frame {saved with pc:=0} i (by rcases hout with h|h;exact Or.inl (by omega);exact Or.inr (by omega))).trans
      (save_index_frame {initial with pc:=0} i hout)
  · exact (run_memory storageAssignments {saved with pc:=0}).trans (run_memory saveAssignments {initial with pc:=0})
  · exact (run_reals storageAssignments {saved with pc:=0}).trans (run_reals saveAssignments {initial with pc:=0})

def restoreCopies : List Assignment := savedIndices.map (fun i => .add i (cacheRegister i) 102090)

theorem run_append (left right : List Assignment) (s : MachineState) :
    run (left++right) s=run right (run left s) := by
  induction left generalizing s with
  | nil => rfl
  | cons a tail ih => exact ih (applyAssignment a s)

theorem restore_copies_index_frame (s : MachineState) (i : ℕ) (hi : 102000 ≤ i) :
    (run restoreCopies s).indices i=s.indices i := by
  have hw : ∀ a,a∈restoreCopies → destination a < 47200 := by decide
  apply run_index_outside
  intro a ha he
  have h := hw a ha
  omega

theorem restore_copy_value {initial current : MachineState} (h : Cache initial current)
    (i : ℕ) (hi : i∈savedIndices) : (run restoreCopies current).indices i=initial.indices i := by
  have he := NLANaturalIndexSSA.run_equations restoreCopies (by decide) current
    (.add i (cacheRegister i) 102090) (List.mem_map.mpr ⟨i,hi,rfl⟩)
  change (run restoreCopies current).indices i=
    (run restoreCopies current).indices (cacheRegister i)+(run restoreCopies current).indices 102090 at he
  have hb : 102000 ≤ cacheRegister i := by unfold cacheRegister;split_ifs <;> omega
  rw [restore_copies_index_frame current (cacheRegister i) hb,
    restore_copies_index_frame current 102090 (by decide),
    h.values i hi,h.zero,Nat.add_zero] at he
  exact he

theorem restore_metadata {initial current : MachineState} (h : Cache initial current)
    (i : ℕ) (hi : i∈savedIndices) (h31 : i≠31) :
    (run restoreAssignments current).indices i=initial.indices i := by
  have hLow : ∀ j,j∈savedIndices → j < 47200 := by decide
  have hiLow := hLow i hi
  change (run (restoreCopies++[
    .add 31 102116 102090,.add 91084 102111 102090,.add 91085 102113 102090,
    .add 91086 102115 102090,.add 91087 102116 102090]) current).indices i=initial.indices i
  rw [run_append]
  refine (run_index_outside _ (run restoreCopies current) i ?_).trans (restore_copy_value h i hi)
  intro a ha he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp only [destination] at he <;> omega

theorem restore_outputs {initial current : MachineState} (h : Cache initial current)
    (s : Storage (initial.indices 0) (initial.indices 31) current) :
    let f := run restoreAssignments current
    f.indices 31=initial.indices 31+12*(initial.indices 0*initial.indices 0) ∧
      f.indices 91084=initial.indices 31+2*(initial.indices 0*initial.indices 0) ∧
      f.indices 91085=initial.indices 31+6*(initial.indices 0*initial.indices 0) ∧
      f.indices 91086=initial.indices 31+10*(initial.indices 0*initial.indices 0) ∧
      f.indices 91087=initial.indices 31+12*(initial.indices 0*initial.indices 0) := by
  simp [restoreAssignments,savedIndices,cacheRegister,run,applyAssignment,destination,value,h.zero,s.x,s.y,s.b,s.frontier]

theorem restore_index_frame (current : MachineState) (i : ℕ) (hi : 47200 ≤ i)
    (hX : i≠91084) (hY : i≠91085) (hB : i≠91086) (hEnd : i≠91087) :
    (run restoreAssignments current).indices i=current.indices i := by
  have hw : ∀ a,a∈restoreAssignments → destination a < 47200 ∨
      destination a=91084 ∨ destination a=91085 ∨ destination a=91086 ∨ destination a=91087 := by decide
  apply run_index_outside
  intro a ha he
  have h := hw a ha
  omega

end NLARootSeedOriginalProductsState
end
