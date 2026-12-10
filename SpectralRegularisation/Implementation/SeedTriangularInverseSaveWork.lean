module

public import SpectralRegularisation.Implementation.SeedTriangularInverseProgramWork

@[expose] public section

/-! Finite SSA and allocation equations for the fixed inverse wrapper.
Scheme constants occur only as literal data in its saved natural registers. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularInverseSave
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
  NLASeedTriangularInverseProgram

theorem safe_cons_iff (a : Assignment) (tail : List Assignment) :
    Safe (a::tail) ↔ destination a ∉ sources a ∧
      destination a ∉ tail.map destination ∧
      (∀ j ∈ sources a,j ∉ tail.map destination) ∧ Safe tail := by
  simp only [Safe,List.mem_map,not_exists,not_and]
  constructor
  · rintro ⟨hSelf,hDest,hSources,hTail⟩
    exact ⟨hSelf,fun b hb he=>hDest b hb he.symm,fun j hj b hb he=>hSources j hj b hb he.symm,hTail⟩
  · rintro ⟨hSelf,hDest,hSources,hTail⟩
    exact ⟨hSelf,fun b hb he=>hDest b hb he.symm,fun j hj b hb he=>hSources j hj b hb he.symm,hTail⟩

theorem safe_maps_congr (left right : List Assignment)
    (hDest : left.map destination=right.map destination)
    (hSources : left.map sources=right.map sources) : Safe left ↔ Safe right := by
  induction left generalizing right with
  | nil=>
    cases right with
    | nil=>rfl
    | cons b tail=>simp at hDest
  | cons a tail ih=>
    cases right with
    | nil=>simp at hDest
    | cons b rest=>
      have hd:=List.cons.inj hDest
      have hs:=List.cons.inj hSources
      rw [safe_cons_iff,safe_cons_iff,hd.1,hd.2,hs.1,ih rest hd.2 hs.2]

theorem save_safe (q R : ℕ) : Safe (saveAssignments q R) := by
  have hd : (saveAssignments q R).map destination=(saveAssignments 0 0).map destination := rfl
  have hs : (saveAssignments q R).map sources=(saveAssignments 0 0).map sources := rfl
  exact (safe_maps_congr _ _ hd hs).2 (by decide)
theorem abi_safe : Safe abiAssignments := by decide
theorem restore_safe : Safe restoreAssignments := by decide
theorem publish_safe : Safe publishAssignments := by decide

theorem save_destination_bounds (q R : ℕ) :
    (saveAssignments q R).all (fun a=>decide (100000 ≤ destination a ∧ destination a < 101000))=true := by
  simp [saveAssignments,destination,List.range_succ]

theorem save_index_frame (q R : ℕ) (s : MachineState) (i : ℕ)
    (hi : i < 100000 ∨ 101000 ≤ i) : (run (saveAssignments q R) s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hb : 100000 ≤ destination a ∧ destination a < 101000 :=
    of_decide_eq_true ((List.all_eq_true.mp (save_destination_bounds q R)) a ha)
  omega

theorem save_equations (q R : ℕ) (s : MachineState) :
    ∀ a ∈ saveAssignments q R,(run (saveAssignments q R) s).indices (destination a)=
      value a (run (saveAssignments q R) s).indices :=
  run_equations _ (save_safe q R) s

theorem save_zero (q R : ℕ) (s : MachineState) :
    (run (saveAssignments q R) s).indices 100090=0 :=
  save_equations q R s (.literal 100090 0) (by simp [saveAssignments])

theorem save_copy (q R : ℕ) (s : MachineState) (d source : ℕ)
    (hm : Assignment.add d source 100090 ∈ saveAssignments q R) (hs : source < 100000) :
    (run (saveAssignments q R) s).indices d=s.indices source := by
  have he:=save_equations q R s (.add d source 100090) hm
  change (run (saveAssignments q R) s).indices d=
    (run (saveAssignments q R) s).indices source+(run (saveAssignments q R) s).indices 100090 at he
  rw [save_zero,Nat.add_zero] at he
  exact he.trans (save_index_frame q R s source (Or.inl hs))

theorem save_metadata (q R : ℕ) (s : MachineState) (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 35) :
    (run (saveAssignments q R) s).indices (100500+i)=s.indices i := by
  apply save_copy q R s (100500+i) i
  · interval_cases i <;> simp [saveAssignments,List.range_succ]
  · omega

theorem save_values (q R : ℕ) (s : MachineState) :
    (run (saveAssignments q R) s).indices 100000=s.indices 0 ∧
    (run (saveAssignments q R) s).indices 100001=s.indices 91082 ∧
    (run (saveAssignments q R) s).indices 100002=s.indices 31 ∧
    (run (saveAssignments q R) s).indices 100003=s.indices 31 ∧
    (run (saveAssignments q R) s).indices 100005=s.indices 31+2*(s.indices 0*s.indices 0) ∧
    (run (saveAssignments q R) s).indices 100006=s.indices 31+2*(s.indices 0*s.indices 0)+
      NLARootSeedInverseWorkspace.workspaceCoefficient q R*(s.indices 0+1)^2 ∧
    (run (saveAssignments q R) s).indices 100009=2*(s.indices 0*s.indices 0) := by
  let f:=(run (saveAssignments q R) s).indices
  have E (a : Assignment) (ha : a ∈ saveAssignments q R) : f (destination a)=value a f :=
    save_equations q R s a ha
  have hz : f 100090=0 := save_zero q R s
  have hn : f 100000=s.indices 0 := save_copy q R s _ _ (by simp [saveAssignments]) (by omega)
  have ha : f 100001=s.indices 91082 := save_copy q R s _ _ (by simp [saveAssignments]) (by omega)
  have hb : f 100002=s.indices 31 := save_copy q R s _ _ (by simp [saveAssignments]) (by omega)
  have ho : f 100003=s.indices 31 := save_copy q R s _ _ (by simp [saveAssignments]) (by omega)
  have hone : f 100091=1 := E (.literal 100091 1) (by simp [saveAssignments])
  have htwo : f 100092=2 := E (.literal 100092 2) (by simp [saveAssignments])
  have hK : f 100094=NLARootSeedInverseWorkspace.workspaceCoefficient q R :=
    E (.literal 100094 (NLARootSeedInverseWorkspace.workspaceCoefficient q R)) (by simp [saveAssignments])
  have hsq : f 100007=s.indices 0*s.indices 0 := by
    have he:=E (.mul 100007 100000 100000) (by simp [saveAssignments])
    simpa only [destination,value,hn] using he
  have hwords : f 100009=2*(s.indices 0*s.indices 0) := by
    have he:=E (.mul 100009 100092 100007) (by simp [saveAssignments])
    simpa only [destination,value,htwo,hsq] using he
  have hplus : f 100008=s.indices 0+1 := by
    have he:=E (.add 100008 100000 100091) (by simp [saveAssignments])
    simpa only [destination,value,hn,hone] using he
  have hpoly : f 100010=(s.indices 0+1)^2 := by
    have he:=E (.mul 100010 100008 100008) (by simp [saveAssignments])
    simpa only [destination,value,hplus,pow_two] using he
  have hcap : f 100011=NLARootSeedInverseWorkspace.workspaceCoefficient q R*(s.indices 0+1)^2 := by
    have he:=E (.mul 100011 100094 100010) (by simp [saveAssignments])
    simpa only [destination,value,hK,hpoly] using he
  have hout : f 100005=s.indices 31+2*(s.indices 0*s.indices 0) := by
    have he:=E (.add 100005 100003 100009) (by simp [saveAssignments])
    simpa only [destination,value,ho,hwords] using he
  have hfront : f 100006=s.indices 31+2*(s.indices 0*s.indices 0)+
      NLARootSeedInverseWorkspace.workspaceCoefficient q R*(s.indices 0+1)^2 := by
    have he:=E (.add 100006 100005 100011) (by simp [saveAssignments])
    simpa only [destination,value,hout,hcap] using he
  exact ⟨hn,ha,hb,ho,hout,hfront,hwords⟩

end NLASeedTriangularInverseSave
end
