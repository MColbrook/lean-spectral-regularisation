module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAllocatedProgramWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Original metadata and fresh buffer geometry created by the actual SSA
prelude. This reuses the reviewed physical-UWT cache/transfer proof pattern. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationAllocatedCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootSeedColumnNormalizationAllocatedProgram

def savedIndices : List ℕ := [104090,104091,104092,104000,
  104015,104016,104017,104018,104019,104020,104021,104022,104023,104024,104025,
  104026,104027,104028,104029,104030,104031,104032,104033,104034,104035,104045,
  91084,91085]

def storageIndices : List ℕ := [104161,104162,104163,104164,104165,104166]

def ProtectedIndex (i : ℕ) : Prop := i  ∈  savedIndices ∨ i  ∈  storageIndices

structure Cache (initial s : MachineState) : Prop where
  count : s.indices 104000=initial.indices 0
  metadata : ∀ i,15 ≤ i → i ≤ 35 → s.indices (104000+i)=initial.indices i
  precision : s.indices 104045=initial.indices 4500
  zero : s.indices 104090=0
  one : s.indices 104091=1
  two : s.indices 104092=2
  x_source : s.indices 91084=initial.indices 91084
  y_source : s.indices 91085=initial.indices 91085

structure Storage (n front : ℕ) (s : MachineState) : Prop where
  source_transpose : s.indices 104161=front
  normalized_transpose : s.indices 104162=front+2*(n*n)
  dual : s.indices 104163=front+4*(n*n)
  right : s.indices 104164=front+6*(n*n)
  factors : s.indices 104165=front+8*(n*n)
  frontier : s.indices 104166=front+8*(n*n)+2*n

theorem protected_bounds (i : ℕ) (hi : ProtectedIndex i) :
    90000 ≤ i ∧ (i < 103000 ∨ 104000 ≤ i) := by
  simp [ProtectedIndex,savedIndices,storageIndices] at hi
  omega

theorem Cache.transfer {initial s t : MachineState} (h : Cache initial s)
    (hf : ∀ i,ProtectedIndex i → t.indices i=s.indices i) : Cache initial t := by
  constructor
  · rw [hf 104000 (by unfold ProtectedIndex;simp [savedIndices])];exact h.count
  · intro i hi hj
    rw [hf (104000+i) (by unfold ProtectedIndex;left;interval_cases i <;> simp [savedIndices])]
    exact h.metadata i hi hj
  · rw [hf 104045 (by unfold ProtectedIndex;simp [savedIndices])];exact h.precision
  · rw [hf 104090 (by unfold ProtectedIndex;simp [savedIndices])];exact h.zero
  · rw [hf 104091 (by unfold ProtectedIndex;simp [savedIndices])];exact h.one
  · rw [hf 104092 (by unfold ProtectedIndex;simp [savedIndices])];exact h.two
  · rw [hf 91084 (by unfold ProtectedIndex;simp [savedIndices])];exact h.x_source
  · rw [hf 91085 (by unfold ProtectedIndex;simp [savedIndices])];exact h.y_source

theorem Storage.transfer {n front : ℕ} {s t : MachineState} (h : Storage n front s)
    (hf : ∀ i,ProtectedIndex i → t.indices i=s.indices i) : Storage n front t := by
  constructor
  · rw [hf 104161 (by unfold ProtectedIndex;right;simp [storageIndices])];exact h.source_transpose
  · rw [hf 104162 (by unfold ProtectedIndex;right;simp [storageIndices])];exact h.normalized_transpose
  · rw [hf 104163 (by unfold ProtectedIndex;right;simp [storageIndices])];exact h.dual
  · rw [hf 104164 (by unfold ProtectedIndex;right;simp [storageIndices])];exact h.right
  · rw [hf 104165 (by unfold ProtectedIndex;right;simp [storageIndices])];exact h.factors
  · rw [hf 104166 (by unfold ProtectedIndex;right;simp [storageIndices])];exact h.frontier

theorem Cache.pc_transfer {initial s : MachineState} (h : Cache initial s) (inputPC outputPC : ℕ) :
    Cache {initial with pc:=inputPC} {s with pc:=outputPC} := {h with}

theorem Storage.pc_transfer {n front : ℕ} {s : MachineState} (h : Storage n front s) (pc : ℕ) :
    Storage n front {s with pc:=pc} := {h with}

theorem setters_protected (args : List Assignment)
    (ha : args  ∈  [yTransposeAssignments,yCopyAssignments,rowsAssignments,xTransposeAssignments,restoreAssignments])
    (s : MachineState) : ∀ i,ProtectedIndex i → (run args s).indices i=s.indices i := by
  have hw : ∀ a,a  ∈  args → ¬ProtectedIndex (destination a) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> unfold ProtectedIndex savedIndices storageIndices <;> decide
  intro i hi
  apply run_index_outside
  intro a ha he
  exact hw a ha (he ▸ hi)

theorem save_safe : NLANaturalIndexSSA.Safe saveAssignments := by decide

theorem save_destination_bounds : saveAssignments.all (fun a => decide
    ((104000 ≤ destination a ∧ destination a < 105000) ∨
      (3200 ≤ destination a ∧ destination a < 3204)))=true := by decide

theorem save_index_frame (s : MachineState) (i : ℕ)
    (hi : i < 104000) (hLow : i < 3200 ∨ 3204 ≤ i) :
    (run saveAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hb : (104000 ≤ destination a ∧ destination a < 105000) ∨
      (3200 ≤ destination a ∧ destination a < 3204) :=
    of_decide_eq_true ((List.all_eq_true.mp save_destination_bounds) a ha)
  omega

theorem save_equations (s : MachineState) : ∀ a ∈ saveAssignments,
    (run saveAssignments s).indices (destination a)=value a (run saveAssignments s).indices :=
  NLANaturalIndexSSA.run_equations saveAssignments save_safe s

theorem save_zero (s : MachineState) : (run saveAssignments s).indices 104090=0 :=
  save_equations s (.literal 104090 0) (by simp [saveAssignments])

theorem save_copy (s : MachineState) (d source : ℕ)
    (hm : Assignment.add d source 104090  ∈  saveAssignments)
    (hs : source < 104000) (hLow : source < 3200 ∨ 3204 ≤ source) :
    (run saveAssignments s).indices d=s.indices source := by
  have he:=save_equations s (.add d source 104090) hm
  change (run saveAssignments s).indices d=(run saveAssignments s).indices source+
    (run saveAssignments s).indices 104090 at he
  rw [save_zero,Nat.add_zero] at he
  exact he.trans (save_index_frame s source hs hLow)

theorem save_cache (initial : MachineState) : Cache initial (run saveAssignments initial) := by
  constructor
  · exact save_copy initial _ _ (by simp [saveAssignments]) (by decide) (Or.inl (by decide))
  · intro i hi hj
    apply save_copy initial (104000+i) i
    · interval_cases i <;> simp [saveAssignments]
    · omega
    · left;omega
  · exact save_copy initial _ _ (by simp [saveAssignments]) (by decide) (Or.inr (by decide))
  · exact save_zero initial
  · exact save_equations initial (.literal 104091 1) (by simp [saveAssignments])
  · exact save_equations initial (.literal 104092 2) (by simp [saveAssignments])
  · exact save_index_frame initial 91084 (by decide) (Or.inr (by decide))
  · exact save_index_frame initial 91085 (by decide) (Or.inr (by decide))

theorem save_storage (initial : MachineState) (n front : ℕ)
    (hn : initial.indices 0=n) (hb : initial.indices 31=front) :
    Storage n front (run saveAssignments initial) := by
  let f:=(run saveAssignments initial).indices
  have E (a : Assignment) (ha : a ∈ saveAssignments) : f (destination a)=value a f :=
    save_equations initial a ha
  have hz : f 104090=0:=save_zero initial
  have ht : f 104092=2:=E (.literal 104092 2) (by simp [saveAssignments])
  have hN : f 104000=n:=(save_copy initial _ _ (by simp [saveAssignments]) (by decide) (Or.inl (by decide))).trans hn
  have hB : f 104031=front:=(save_copy initial _ _ (by simp [saveAssignments]) (by decide) (Or.inl (by decide))).trans hb
  have hSquare : f 104107=n*n := by
    simpa only [destination,value,hN] using E (.mul 104107 104000 104000) (by simp [saveAssignments])
  have hSpan : f 104108=2*(n*n) := by
    simpa only [destination,value,hSquare,ht,Nat.mul_comm] using
      E (.mul 104108 104107 104092) (by simp [saveAssignments])
  have hSource : f 104161=front := by
    simpa only [destination,value,hB,hz,Nat.add_zero] using
      E (.add 104161 104031 104090) (by simp [saveAssignments])
  have hNT : f 104162=front+2*(n*n) := by
    simpa only [destination,value,hSource,hSpan] using
      E (.add 104162 104161 104108) (by simp [saveAssignments])
  have hD : f 104163=front+4*(n*n) := by
    have he:=E (.add 104163 104162 104108) (by simp [saveAssignments])
    simp only [destination,value,hNT,hSpan] at he
    omega
  have hX : f 104164=front+6*(n*n) := by
    have he:=E (.add 104164 104163 104108) (by simp [saveAssignments])
    simp only [destination,value,hD,hSpan] at he
    omega
  have hF : f 104165=front+8*(n*n) := by
    have he:=E (.add 104165 104164 104108) (by simp [saveAssignments])
    simp only [destination,value,hX,hSpan] at he
    omega
  have h2N : f 104109=2*n := by
    simpa only [destination,value,hN,ht,Nat.mul_comm] using
      E (.mul 104109 104000 104092) (by simp [saveAssignments])
  have hEnd : f 104166=front+8*(n*n)+2*n := by
    simpa only [destination,value,hF,h2N] using
      E (.add 104166 104165 104109) (by simp [saveAssignments])
  exact ⟨hSource,hNT,hD,hX,hF,hEnd⟩

end NLARootSeedColumnNormalizationAllocatedCache
end
