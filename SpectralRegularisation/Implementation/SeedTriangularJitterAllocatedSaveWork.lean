module

public import SpectralRegularisation.Implementation.SeedTriangularJitterAllocatedProgramWork

@[expose] public section

/-! Kernel-certified finite SSA and actual saved-register equations. These
facts describe the executed allocator, not supplied dimension/pointer data. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularJitterAllocatedSave
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
  NLASeedTriangularJitterAllocatedProgram

theorem save_safe : Safe (saveAssignments) := by decide
theorem copy_safe : Safe copyAssignments := by decide
theorem gather_safe : Safe gatherAssignments := by decide
theorem restore_safe : Safe restoreAssignments := by decide
theorem publish_safe : Safe publishAssignments := by decide

theorem save_destination_bounds :
    (saveAssignments).all (fun a=>decide (100000 ≤ destination a ∧ destination a < 102000))=true := by
  decide

theorem save_index_frame (s : MachineState) (i : ℕ)
    (hi : i < 100000 ∨ 102000 ≤ i) : (run (saveAssignments) s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hb : 100000 ≤ destination a ∧ destination a < 102000 :=
    of_decide_eq_true ((List.all_eq_true.mp (save_destination_bounds)) a ha)
  omega

theorem save_equations (s : MachineState) :
    ∀ a ∈ saveAssignments,
      (run (saveAssignments) s).indices (destination a)=
        value a (run (saveAssignments) s).indices :=
  run_equations _ (save_safe) s

theorem save_zero (s : MachineState) :
    (run (saveAssignments) s).indices 100090=0 := by
  exact save_equations s (.literal 100090 0) (by simp [saveAssignments])

theorem save_copy (s : MachineState) (d source : ℕ)
    (hm : Assignment.add d source 100090 ∈ saveAssignments) (hs : source < 100000) :
    (run (saveAssignments) s).indices d=s.indices source := by
  have he:=save_equations s (.add d source 100090) hm
  change (run (saveAssignments) s).indices d=
    (run (saveAssignments) s).indices source+(run (saveAssignments) s).indices 100090 at he
  rw [save_zero,Nat.add_zero] at he
  exact he.trans (save_index_frame s source (Or.inl hs))

theorem save_metadata (s : MachineState) (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 35) :
    (run (saveAssignments) s).indices (100500+i)=s.indices i := by
  apply save_copy s (100500+i) i
  · interval_cases i <;> simp [saveAssignments,List.range_succ]
  · omega

theorem save_values (s : MachineState) :
    (run saveAssignments s).indices 100000=s.indices 0 ∧
    (run saveAssignments s).indices 100001=s.indices 31 ∧
    (run saveAssignments s).indices 100002=s.indices 91065 ∧
    (run saveAssignments s).indices 100004=2*(s.indices 0*s.indices 0) ∧
    (run saveAssignments s).indices 100005=2*s.indices 0 ∧
    (run saveAssignments s).indices 100006=s.indices 31+2*(s.indices 0*s.indices 0)+2*s.indices 0 ∧
    (run saveAssignments s).indices 100007=s.indices 31+2*(s.indices 0*s.indices 0)+4*s.indices 0 ∧
    (run saveAssignments s).indices 100008=s.indices 0+1 := by
  let f:=(run saveAssignments s).indices
  have E (a : Assignment) (ha : a ∈ saveAssignments) : f (destination a)=value a f :=
    save_equations s a ha
  have hz : f 100090=0 := save_zero s
  have hn : f 100000=s.indices 0 := save_copy s _ _ (by simp [saveAssignments]) (by omega)
  have hb : f 100001=s.indices 31 := save_copy s _ _ (by simp [saveAssignments]) (by omega)
  have hs : f 100002=s.indices 91065 := save_copy s _ _ (by simp [saveAssignments]) (by omega)
  have hone : f 100091=1 := E (.literal 100091 1) (by simp [saveAssignments])
  have htwo : f 100092=2 := E (.literal 100092 2) (by simp [saveAssignments])
  have hsq : f 100003=s.indices 0*s.indices 0 := by
    have he:=E (.mul 100003 100000 100000) (by simp [saveAssignments])
    simpa only [destination,value,hn] using he
  have hwords : f 100004=2*(s.indices 0*s.indices 0) := by
    have he:=E (.mul 100004 100092 100003) (by simp [saveAssignments])
    simpa only [destination,value,htwo,hsq] using he
  have hnodes : f 100005=2*s.indices 0 := by
    have he:=E (.mul 100005 100092 100000) (by simp [saveAssignments])
    simpa only [destination,value,htwo,hn] using he
  have hTend : f 100009=s.indices 31+2*(s.indices 0*s.indices 0) := by
    have he:=E (.add 100009 100001 100004) (by simp [saveAssignments])
    simpa only [destination,value,hb,hwords] using he
  have hvals : f 100006=s.indices 31+2*(s.indices 0*s.indices 0)+2*s.indices 0 := by
    have he:=E (.add 100006 100009 100005) (by simp [saveAssignments])
    simpa only [destination,value,hTend,hnodes] using he
  have hfront : f 100007=s.indices 31+2*(s.indices 0*s.indices 0)+4*s.indices 0 := by
    have he:=E (.add 100007 100006 100005) (by simp [saveAssignments])
    simp only [destination,value,hvals,hnodes] at he
    omega
  have hstride : f 100008=s.indices 0+1 := by
    have he:=E (.add 100008 100000 100091) (by simp [saveAssignments])
    simpa only [destination,value,hn,hone] using he
  exact ⟨hn,hb,hs,hwords,hnodes,hvals,hfront,hstride⟩

end NLASeedTriangularJitterAllocatedSave
end
