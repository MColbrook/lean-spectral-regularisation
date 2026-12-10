module

public import SpectralRegularisation.Implementation.RootSeedFlatVectorProgramWork

@[expose] public section

/-! Exact original metadata and two-vector geometry from ordinary SSA
assignments. Reuses the reviewed normalization cache/SSA proof pattern;
no private source or object is silently enrolled as trusted input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedFlatVectorCache
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedFlatVectorProgram

def savedIndices : List ℕ := [104500,104515,104516,104517,104518,104519,104520,
  104521,104522,104523,104524,104525,104526,104527,104528,104529,104530,104531,
  104532,104533,104534,104535,104545,104550,104551,104552,104590,104591]

def ProtectedIndex (i : ℕ) : Prop := i ∈ savedIndices

structure Cache (initial s : MachineState) : Prop where
  count : s.indices 104500=initial.indices 0
  metadata : ∀ i,15 ≤ i → i ≤ 35 → s.indices (104500+i)=initial.indices i
  precision : s.indices 104545=initial.indices 4500
  source : s.indices 104550=initial.indices 31
  output : s.indices 104551=initial.indices 31+2*initial.indices 0
  frontier : s.indices 104552=initial.indices 31+4*initial.indices 0
  zero : s.indices 104590=0
  one : s.indices 104591=1

theorem protected_bound (i : ℕ) (hi : ProtectedIndex i) : 104000 ≤ i := by
  simp [ProtectedIndex,savedIndices] at hi
  omega

theorem Cache.transfer {initial s t : MachineState} (h : Cache initial s)
    (hf : ∀ i,ProtectedIndex i → t.indices i=s.indices i) : Cache initial t := by
  constructor
  · rw [hf 104500 (by simp [ProtectedIndex,savedIndices])];exact h.count
  · intro i hi hj
    rw [hf (104500+i) (by unfold ProtectedIndex;interval_cases i <;> simp [savedIndices])]
    exact h.metadata i hi hj
  · rw [hf 104545 (by simp [ProtectedIndex,savedIndices])];exact h.precision
  · rw [hf 104550 (by simp [ProtectedIndex,savedIndices])];exact h.source
  · rw [hf 104551 (by simp [ProtectedIndex,savedIndices])];exact h.output
  · rw [hf 104552 (by simp [ProtectedIndex,savedIndices])];exact h.frontier
  · rw [hf 104590 (by simp [ProtectedIndex,savedIndices])];exact h.zero
  · rw [hf 104591 (by simp [ProtectedIndex,savedIndices])];exact h.one

theorem save_safe : NLANaturalIndexSSA.Safe saveAssignments := by decide

theorem save_destination_bound : saveAssignments.all (fun a => decide (104000 ≤ destination a))=true := by decide

theorem save_low (s : MachineState) (i : ℕ) (hi : i < 104000) :
    (run saveAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hb := of_decide_eq_true ((List.all_eq_true.mp save_destination_bound) a ha)
  omega

theorem save_equations (s : MachineState) :
    ∀ a ∈ saveAssignments,(run saveAssignments s).indices (destination a)=
      value a (run saveAssignments s).indices :=
  NLANaturalIndexSSA.run_equations saveAssignments save_safe s

theorem save_zero (s : MachineState) : (run saveAssignments s).indices 104590=0 := by
  exact save_equations s (.literal 104590 0) (by simp [saveAssignments])

theorem save_copy (s : MachineState) (d source : ℕ)
    (hm : Assignment.add d source 104590 ∈ saveAssignments) (hs : source < 104000) :
    (run saveAssignments s).indices d=s.indices source := by
  have he:=save_equations s (.add d source 104590) hm
  change (run saveAssignments s).indices d=(run saveAssignments s).indices source+
    (run saveAssignments s).indices 104590 at he
  rw [save_low s source hs,save_zero,Nat.add_zero] at he
  exact he

theorem save_cache (s : MachineState) : Cache s (run saveAssignments s) := by
  have hc:=save_copy s 104500 0 (by simp [saveAssignments]) (by decide)
  have hs:=save_copy s 104550 31 (by simp [saveAssignments]) (by decide)
  have hz:=save_zero s
  have h2 : (run saveAssignments s).indices 104592=2 :=
    save_equations s (.literal 104592 2) (by simp [saveAssignments])
  have h4 : (run saveAssignments s).indices 104594=4 :=
    save_equations s (.literal 104594 4) (by simp [saveAssignments])
  have h2n : (run saveAssignments s).indices 104553=2*s.indices 0 := by
    simpa only [destination,value,hc,h2,Nat.mul_comm] using
      save_equations s (.mul 104553 104500 104592) (by simp [saveAssignments])
  have h4n : (run saveAssignments s).indices 104554=4*s.indices 0 := by
    simpa only [destination,value,hc,h4,Nat.mul_comm] using
      save_equations s (.mul 104554 104500 104594) (by simp [saveAssignments])
  refine ⟨hc,?_,save_copy s _ _ (by simp [saveAssignments]) (by decide),hs,?_,?_,hz,?_⟩
  · intro i hi hj
    apply save_copy s (104500+i) i _ (by omega)
    interval_cases i <;> simp [saveAssignments]
  · simpa only [destination,value,hs,h2n] using
      save_equations s (.add 104551 104550 104553) (by simp [saveAssignments])
  · simpa only [destination,value,hs,h4n] using
      save_equations s (.add 104552 104550 104554) (by simp [saveAssignments])
  · exact save_equations s (.literal 104591 1) (by simp [saveAssignments])

theorem setters_preserve (args : List Assignment)
    (ha : args ∈ [normAssignments,restoreAssignments]) (s : MachineState)
    (i : ℕ) (hi : ProtectedIndex i) : (run args s).indices i=s.indices i := by
  apply run_index_outside
  intro a hmem he
  have hb : args.all (fun b => decide (destination b < 104000))=true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> decide
  have hd : destination a < 104000 := of_decide_eq_true ((List.all_eq_true.mp hb) a hmem)
  have hp:=protected_bound i hi
  omega

end NLARootSeedFlatVectorCache
end
