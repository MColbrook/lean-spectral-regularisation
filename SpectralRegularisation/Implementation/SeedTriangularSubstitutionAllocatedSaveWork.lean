module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionAllocatedProgramWork

@[expose] public section

/-! Kernel-certified finite SSA and actual saved-register equations. These
facts describe the executed allocator, not supplied dimension/pointer data. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionAllocatedSave
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
  NLASeedTriangularSubstitutionAllocatedProgram

theorem save_safe : Safe (saveAssignments) := by decide
theorem abi_safe : Safe abiAssignments := by decide
theorem restore_safe : Safe restoreAssignments := by decide
theorem publish_safe : Safe publishAssignments := by decide

theorem save_destination_bounds :
    (saveAssignments).all (fun a=>decide (100000 ≤ destination a ∧ destination a < 101000))=true := by
  decide

theorem save_index_frame (s : MachineState) (i : ℕ)
    (hi : i < 100000 ∨ 101000 ≤ i) : (run (saveAssignments) s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hb : 100000 ≤ destination a ∧ destination a < 101000 :=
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
    (run saveAssignments s).indices 100002=s.indices 91080 ∧
    (run saveAssignments s).indices 100003=s.indices 91081 ∧
    (run saveAssignments s).indices 100004=s.indices 31 ∧
    (run saveAssignments s).indices 100005=s.indices 31+2*(s.indices 0*s.indices 0) ∧
    (run saveAssignments s).indices 100006=s.indices 31+2*(s.indices 0*s.indices 0)+4 ∧
    (run saveAssignments s).indices 100009=2*(s.indices 0*s.indices 0) := by
  let f:=(run saveAssignments s).indices
  have E (a : Assignment) (ha : a ∈ saveAssignments) : f (destination a)=value a f :=
    save_equations s a ha
  have hz : f 100090=0 := save_zero s
  have hn : f 100000=s.indices 0 := save_copy s _ _ (by simp [saveAssignments]) (by omega)
  have hb : f 100001=s.indices 31 := save_copy s _ _ (by simp [saveAssignments]) (by omega)
  have hT : f 100002=s.indices 91080 := save_copy s _ _ (by simp [saveAssignments]) (by omega)
  have hV : f 100003=s.indices 91081 := save_copy s _ _ (by simp [saveAssignments]) (by omega)
  have htwo : f 100092=2 := E (.literal 100092 2) (by simp [saveAssignments])
  have hfour : f 100093=4 := E (.literal 100093 4) (by simp [saveAssignments])
  have hsq : f 100007=s.indices 0*s.indices 0 := by
    have he:=E (.mul 100007 100000 100000) (by simp [saveAssignments])
    simpa only [destination,value,hn] using he
  have hwords : f 100009=2*(s.indices 0*s.indices 0) := by
    have he:=E (.mul 100009 100092 100007) (by simp [saveAssignments])
    simpa only [destination,value,htwo,hsq] using he
  have hS : f 100004=s.indices 31 := by
    have he:=E (.add 100004 100001 100090) (by simp [saveAssignments])
    simpa only [destination,value,hb,hz,Nat.add_zero] using he
  have hscratch : f 100005=s.indices 31+2*(s.indices 0*s.indices 0) := by
    have he:=E (.add 100005 100004 100009) (by simp [saveAssignments])
    simpa only [destination,value,hS,hwords] using he
  have hfront : f 100006=s.indices 31+2*(s.indices 0*s.indices 0)+4 := by
    have he:=E (.add 100006 100005 100093) (by simp [saveAssignments])
    simpa only [destination,value,hscratch,hfour] using he
  exact ⟨hn,hb,hT,hV,hS,hscratch,hfront,hwords⟩

end NLASeedTriangularSubstitutionAllocatedSave
end
