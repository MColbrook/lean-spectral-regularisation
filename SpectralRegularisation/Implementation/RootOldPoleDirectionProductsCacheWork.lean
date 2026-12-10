module

public import SpectralRegularisation.Implementation.RootOldPoleDirectionProductsProgramWork

@[expose] public section

/-! Original metadata, actual allocation geometry and live X/Y/q pointers.
This adapts the reviewed flat-vector SSA/cache pattern with attribution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleDirectionProductsCache
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootOldPoleDirectionProductsProgram

def savedIndices : List ℕ := [104800,104815,104816,104817,104818,104819,104820,
  104821,104822,104823,104824,104825,104826,104827,104828,104829,104830,104831,
  104832,104833,104834,104835,104845,104861,104862,104863,104864,104890,104891,
  91088,91089,91092]

def ProtectedIndex (i : ℕ) : Prop := i ∈ savedIndices

structure Cache (initial s : MachineState) : Prop where
  count : s.indices 104800=initial.indices 0
  metadata : ∀ i,15 ≤ i → i ≤ 35 → s.indices (104800+i)=initial.indices i
  precision : s.indices 104845=initial.indices 4500
  transpose : s.indices 104861=initial.indices 31
  u : s.indices 104862=initial.indices 31+2*(initial.indices 0*initial.indices 0)
  row : s.indices 104863=initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0
  frontier : s.indices 104864=initial.indices 31+2*(initial.indices 0*initial.indices 0)+4*initial.indices 0
  zero : s.indices 104890=0
  one : s.indices 104891=1
  x_source : s.indices 91088=initial.indices 91088
  y_source : s.indices 91089=initial.indices 91089
  q_source : s.indices 91092=initial.indices 91092

theorem protected_bound (i : ℕ) (hi : ProtectedIndex i) : 90000 ≤ i := by
  simp [ProtectedIndex,savedIndices] at hi
  omega

theorem Cache.transfer {initial s t : MachineState} (h : Cache initial s)
    (hf : ∀ i,ProtectedIndex i → t.indices i=s.indices i) : Cache initial t := by
  constructor
  · rw [hf 104800 (by simp [ProtectedIndex,savedIndices])];exact h.count
  · intro i hi hj
    rw [hf (104800+i) (by unfold ProtectedIndex;interval_cases i <;> simp [savedIndices])]
    exact h.metadata i hi hj
  · rw [hf 104845 (by simp [ProtectedIndex,savedIndices])];exact h.precision
  · rw [hf 104861 (by simp [ProtectedIndex,savedIndices])];exact h.transpose
  · rw [hf 104862 (by simp [ProtectedIndex,savedIndices])];exact h.u
  · rw [hf 104863 (by simp [ProtectedIndex,savedIndices])];exact h.row
  · rw [hf 104864 (by simp [ProtectedIndex,savedIndices])];exact h.frontier
  · rw [hf 104890 (by simp [ProtectedIndex,savedIndices])];exact h.zero
  · rw [hf 104891 (by simp [ProtectedIndex,savedIndices])];exact h.one
  · rw [hf 91088 (by simp [ProtectedIndex,savedIndices])];exact h.x_source
  · rw [hf 91089 (by simp [ProtectedIndex,savedIndices])];exact h.y_source
  · rw [hf 91092 (by simp [ProtectedIndex,savedIndices])];exact h.q_source

theorem save_safe : NLANaturalIndexSSA.Safe saveAssignments := by decide

theorem save_destination_bound : saveAssignments.all (fun a => decide
    ((104000 ≤ destination a ∧ destination a < 105000) ∨
      (3200 ≤ destination a ∧ destination a ≤ 3203)))=true := by decide

theorem save_frame (s : MachineState) (i : ℕ)
    (hi : i < 3200 ∨ 3204 ≤ i) (hj : i < 104000 ∨ 105000 ≤ i) :
    (run saveAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hb := of_decide_eq_true ((List.all_eq_true.mp save_destination_bound) a ha)
  omega

theorem save_equations (s : MachineState) :
    ∀ a ∈ saveAssignments,(run saveAssignments s).indices (destination a)=
      value a (run saveAssignments s).indices :=
  NLANaturalIndexSSA.run_equations saveAssignments save_safe s

theorem save_zero (s : MachineState) : (run saveAssignments s).indices 104890=0 :=
  save_equations s (.literal 104890 0) (by simp [saveAssignments])

theorem save_copy (s : MachineState) (d source : ℕ)
    (hm : Assignment.add d source 104890 ∈ saveAssignments)
    (hs : source < 3200 ∨ 3204 ≤ source) (ht : source < 104000 ∨ 105000 ≤ source) :
    (run saveAssignments s).indices d=s.indices source := by
  have he:=save_equations s (.add d source 104890) hm
  change (run saveAssignments s).indices d=(run saveAssignments s).indices source+
    (run saveAssignments s).indices 104890 at he
  rw [save_frame s source hs ht,save_zero,Nat.add_zero] at he
  exact he

theorem save_cache (s : MachineState) : Cache s (run saveAssignments s) := by
  have hc:=save_copy s 104800 0 (by simp [saveAssignments]) (by decide) (by decide)
  have hb:=save_copy s 104861 31 (by simp [saveAssignments]) (by decide) (by decide)
  have hz:=save_zero s
  have h2 : (run saveAssignments s).indices 104892=2 :=
    save_equations s (.literal 104892 2) (by simp [saveAssignments])
  have hSq : (run saveAssignments s).indices 104867=s.indices 0*s.indices 0 := by
    simpa only [destination,value,hc] using
      save_equations s (.mul 104867 104800 104800) (by simp [saveAssignments])
  have hWidth : (run saveAssignments s).indices 104868=2*(s.indices 0*s.indices 0) := by
    simpa only [destination,value,hSq,h2,Nat.mul_comm] using
      save_equations s (.mul 104868 104867 104892) (by simp [saveAssignments])
  have h2n : (run saveAssignments s).indices 104869=2*s.indices 0 := by
    simpa only [destination,value,hc,h2,Nat.mul_comm] using
      save_equations s (.mul 104869 104800 104892) (by simp [saveAssignments])
  have hu : (run saveAssignments s).indices 104862=s.indices 31+2*(s.indices 0*s.indices 0) := by
    simpa only [destination,value,hb,hWidth] using
      save_equations s (.add 104862 104861 104868) (by simp [saveAssignments])
  have hr : (run saveAssignments s).indices 104863=s.indices 31+2*(s.indices 0*s.indices 0)+2*s.indices 0 := by
    simpa only [destination,value,hu,h2n] using
      save_equations s (.add 104863 104862 104869) (by simp [saveAssignments])
  have he : (run saveAssignments s).indices 104864=s.indices 31+2*(s.indices 0*s.indices 0)+4*s.indices 0 := by
    have h:=save_equations s (.add 104864 104863 104869) (by simp [saveAssignments])
    simp only [destination,value,hr,h2n] at h
    omega
  refine ⟨hc,?_,save_copy s _ _ (by simp [saveAssignments]) (by decide) (by decide),hb,hu,hr,he,hz,?_,?_,?_,?_⟩
  · intro i hi hj
    apply save_copy s (104800+i) i _ (by left;omega) (by left;omega)
    interval_cases i <;> simp [saveAssignments]
  · exact save_equations s (.literal 104891 1) (by simp [saveAssignments])
  · exact save_frame s _ (by decide) (by decide)
  · exact save_frame s _ (by decide) (by decide)
  · exact save_frame s _ (by decide) (by decide)

theorem setters_preserve (args : List Assignment)
    (ha : args ∈ [uAssignments,rowAssignments,restoreAssignments]) (s : MachineState)
    (i : ℕ) (hi : ProtectedIndex i) : (run args s).indices i=s.indices i := by
  have hw : ∀ a,a ∈ args → ¬ProtectedIndex (destination a) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> unfold ProtectedIndex <;> decide
  apply run_index_outside
  intro a hmem he
  exact hw a hmem (he ▸ hi)

end NLARootOldPoleDirectionProductsCache
end
