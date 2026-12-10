module

public import SpectralRegularisation.Implementation.SeedEigenvectorDirectProgramWork

@[expose] public section

/-! Kernel-certified finite SSA and actual saved-register equations. These
facts describe the executed allocator, not supplied dimension/pointer data. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedEigenvectorDirectSave
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
  NLASeedEigenvectorDirectProgram

theorem save_safe : Safe (saveAssignments) := by decide
theorem matrix_safe : Safe matrixAssignments := by decide
theorem restore_safe : Safe restoreAssignments := by decide
theorem publish_safe : Safe publishAssignments := by decide

theorem save_destination_bounds :
    (saveAssignments).all (fun a=>decide (98000 ≤ destination a ∧ destination a < 100000))=true := by
  decide

theorem save_index_frame (s : MachineState) (i : ℕ)
    (hi : i < 98000 ∨ 100000 ≤ i) : (run (saveAssignments) s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hb : 98000 ≤ destination a ∧ destination a < 100000 :=
    of_decide_eq_true ((List.all_eq_true.mp (save_destination_bounds)) a ha)
  omega

theorem save_equations (s : MachineState) :
    ∀ a ∈ saveAssignments,
      (run (saveAssignments) s).indices (destination a)=
        value a (run (saveAssignments) s).indices :=
  run_equations _ (save_safe) s

theorem save_zero (s : MachineState) :
    (run (saveAssignments) s).indices 99990=0 := by
  exact save_equations s (.literal 99990 0) (by simp [saveAssignments])

theorem save_copy (s : MachineState) (d source : ℕ)
    (hm : Assignment.add d source 99990 ∈ saveAssignments) (hs : source < 98000) :
    (run (saveAssignments) s).indices d=s.indices source := by
  have he:=save_equations s (.add d source 99990) hm
  change (run (saveAssignments) s).indices d=
    (run (saveAssignments) s).indices source+(run (saveAssignments) s).indices 99990 at he
  rw [save_zero,Nat.add_zero] at he
  exact he.trans (save_index_frame s source (Or.inl hs))

theorem save_metadata (s : MachineState) (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 35) :
    (run (saveAssignments) s).indices (99500+i)=s.indices i := by
  apply save_copy s (99500+i) i
  · interval_cases i <;> simp [saveAssignments,List.range_succ]
  · omega

theorem save_values (s : MachineState) :
    (run (saveAssignments) s).indices 99000=s.indices 0 ∧
    (run (saveAssignments) s).indices 99001=s.indices 29 ∧
    (run (saveAssignments) s).indices 99002=s.indices 91051 ∧
    (run (saveAssignments) s).indices 99003=s.indices 31 ∧
    (run (saveAssignments) s).indices 99004=s.indices 0*s.indices 0 ∧
    (run (saveAssignments) s).indices 99005=2*(s.indices 0*s.indices 0) ∧
    (run (saveAssignments) s).indices 99006=s.indices 31+2*(s.indices 0*s.indices 0) ∧
    (run (saveAssignments) s).indices 99007=s.indices 31+4*(s.indices 0*s.indices 0) ∧
    (run (saveAssignments) s).indices 98000=s.indices 0 ∧
    (run (saveAssignments) s).indices 98001=s.indices 91051 ∧
    (run (saveAssignments) s).indices 98002=s.indices 31 := by
  let f:=(run (saveAssignments) s).indices
  have E (a : Assignment) (ha : a ∈ saveAssignments) : f (destination a)=value a f :=
    save_equations s a ha
  have hz : f 99990=0 := save_zero s
  have hn : f 99000=s.indices 0 := save_copy s _ _ (by simp [saveAssignments]) (by omega)
  have hr : f 99001=s.indices 29 := save_copy s _ _ (by simp [saveAssignments]) (by omega)
  have hnodes : f 99002=s.indices 91051 := save_copy s _ _ (by simp [saveAssignments]) (by omega)
  have hb : f 99003=s.indices 31 := save_copy s _ _ (by simp [saveAssignments]) (by omega)
  have hone : f 99991=1 := E (.literal 99991 1) (by simp [saveAssignments])
  have htwo : f 99992=2 := E (.literal 99992 2) (by simp [saveAssignments])
  have hsq : f 99004=s.indices 0*s.indices 0 := by
    have he:=E (.mul 99004 99000 99000) (by simp [saveAssignments])
    simpa only [destination,value,hn] using he
  have hwords : f 99005=2*(s.indices 0*s.indices 0) := by
    have he:=E (.mul 99005 99992 99004) (by simp [saveAssignments])
    simpa only [destination,value,htwo,hsq] using he
  have hF : f 99006=s.indices 31+2*(s.indices 0*s.indices 0) := by
    have he:=E (.add 99006 99003 99005) (by simp [saveAssignments])
    simpa only [destination,value,hb,hwords] using he
  have hEnd : f 99007=s.indices 31+4*(s.indices 0*s.indices 0) := by
    have he:=E (.add 99007 99006 99005) (by simp [saveAssignments])
    simp only [destination,value,hF,hwords] at he
    omega
  have hnABI : f 98000=s.indices 0 := by
    have he:=E (.add 98000 99000 99990) (by simp [saveAssignments])
    simpa only [destination,value,hn,hz,Nat.add_zero] using he
  have hNodesABI : f 98001=s.indices 91051 := by
    have he:=E (.add 98001 99002 99990) (by simp [saveAssignments])
    simpa only [destination,value,hnodes,hz,Nat.add_zero] using he
  have hOutABI : f 98002=s.indices 31 := by
    have he:=E (.add 98002 99003 99990) (by simp [saveAssignments])
    simpa only [destination,value,hb,hz,Nat.add_zero] using he
  exact ⟨hn,hr,hnodes,hb,hsq,hwords,hF,hEnd,hnABI,hNodesABI,hOutABI⟩

end NLASeedEigenvectorDirectSave
end
