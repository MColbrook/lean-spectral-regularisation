module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsProgramWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Kernel-certified actual SSA equations for the allocating header.
Every dimension, cache and pointer below is computed by its fixed code. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsState
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
  NLAIndividualAllocatedDirectionsProgram NLAIndividualPhysicalSigns

def headerState (s : MachineState) : MachineState := run headerAssignments {s with pc:=0}

theorem header_safe : Safe headerAssignments := by decide +kernel

theorem header_write_regions : headerAssignments.all (fun a=>decide
    (110000 ≤ destination a ∧ destination a < 112000 ∧ destination a≠110001 ∧
      destination a≠110002 ∧ destination a≠110003))=true := by decide +kernel

theorem header_index_frame (s : MachineState) (i : ℕ)
    (hi : i < 110000 ∨ 112000 ≤ i ∨ i∈[110001,110002,110003]) :
    (headerState s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hw:=of_decide_eq_true ((List.all_eq_true.mp header_write_regions) a ha)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

theorem header_equations (s : MachineState) : ∀ a,a∈headerAssignments →
    (headerState s).indices (destination a)=value a (headerState s).indices :=
  run_equations headerAssignments header_safe {s with pc:=0}

theorem header_constants (s : MachineState) :
    (headerState s).indices 110910=0 ∧ (headerState s).indices 110911=1 ∧
      (headerState s).indices 110912=2 ∧ (headerState s).indices 110913=10000 := by
  have h:=header_equations s
  exact ⟨h (.literal 110910 0) (by simp [headerAssignments]),
    h (.literal 110911 1) (by simp [headerAssignments]),
    h (.literal 110912 2) (by simp [headerAssignments]),
    h (.literal 110913 10000) (by simp [headerAssignments])⟩

theorem header_copy (s : MachineState) (d source : ℕ)
    (hm : Assignment.add d source 110910 ∈ headerAssignments) (hs : source < 110000) :
    (headerState s).indices d=s.indices source := by
  have he:=header_equations s (.add d source 110910) hm
  change (headerState s).indices d=(headerState s).indices source+(headerState s).indices 110910 at he
  rw [(header_constants s).1,Nat.add_zero,header_index_frame s source (Or.inl hs)] at he
  exact he

theorem header_cache (s : MachineState) (entry : ℕ×ℕ) (hm : entry∈protectedIndices.zipIdx) :
    (headerState s).indices (110940+entry.2)=s.indices entry.1 := by
  have hb : ∀ e,e∈protectedIndices.zipIdx → e.1 < 110000 := by decide
  apply header_copy s (110940+entry.2) entry.1 ?_ (hb entry hm)
  have hsave : Assignment.add (110940+entry.2) entry.1 110910 ∈ saveAssignments :=
    List.mem_map.mpr ⟨entry,hm,rfl⟩
  simp only [headerAssignments,List.mem_append]
  tauto

theorem header_dimensions (s : MachineState) :
    (headerState s).indices 110000=s.indices 0 ∧
      (headerState s).indices 110900=s.indices 31 ∧
      (headerState s).indices 110005=s.indices 0*s.indices 0 ∧
      (headerState s).indices 110006=2*(s.indices 0*s.indices 0) ∧
      (headerState s).indices 110007=2*s.indices 0 := by
  let f:=(headerState s).indices
  have E (a : Assignment) (ha : a∈headerAssignments) : f (destination a)=value a f :=
    header_equations s a ha
  have hn : f 110000=s.indices 0 := header_copy s _ _ (by simp [headerAssignments,layoutAssignments]) (by decide)
  have hb : f 110900=s.indices 31 := header_copy s _ _ (by simp [headerAssignments,layoutAssignments]) (by decide)
  have ht : f 110912=2 := (header_constants s).2.2.1
  have hs : f 110005=s.indices 0*s.indices 0 := by
    simpa only [destination,value,hn] using E (.mul 110005 110000 110000)
      (by simp [headerAssignments,layoutAssignments])
  have hw : f 110006=2*(s.indices 0*s.indices 0) := by
    simpa only [destination,value,hs,ht,Nat.mul_comm] using E (.mul 110006 110005 110912)
      (by simp [headerAssignments,layoutAssignments])
  have hv : f 110007=2*s.indices 0 := by
    simpa only [destination,value,hn,ht,Nat.mul_comm] using E (.mul 110007 110000 110912)
      (by simp [headerAssignments,layoutAssignments])
  exact ⟨hn,hb,hs,hw,hv⟩

theorem header_virtual (s : MachineState) :
    (headerState s).indices 110020=virtualLeft (s.indices 0) ∧
      (headerState s).indices 110021=virtualRight (s.indices 0) ∧
      (headerState s).indices 110022=virtualWeights (s.indices 0) ∧
      (headerState s).indices 110023=arenaLength (s.indices 0) := by
  let f:=(headerState s).indices
  have E (a : Assignment) (ha : a∈headerAssignments) : f (destination a)=value a f :=
    header_equations s a ha
  have hn : f 110000=s.indices 0 := (header_dimensions s).1
  have hw : f 110006=2*(s.indices 0*s.indices 0) := (header_dimensions s).2.2.2.1
  have hone : f 110911=1 := (header_constants s).2.1
  have hC : f 110913=10000 := (header_constants s).2.2.2
  have hPlus : f 110004=s.indices 0+1 := by
    simpa only [destination,value,hn,hone] using E (.add 110004 110000 110911)
      (by simp [headerAssignments,layoutAssignments])
  have hSquare : f 110008=(s.indices 0+1)^2 := by
    simpa only [destination,value,hPlus,pow_two] using E (.mul 110008 110004 110004)
      (by simp [headerAssignments,layoutAssignments])
  have hLeft : f 110020=virtualLeft (s.indices 0) := by
    simpa only [destination,value,hC,hSquare,virtualLeft] using E (.mul 110020 110913 110008)
      (by simp [headerAssignments,layoutAssignments])
  have hRight : f 110021=virtualRight (s.indices 0) := by
    simpa only [destination,value,hLeft,hw,virtualRight,pow_two] using E (.add 110021 110020 110006)
      (by simp [headerAssignments,layoutAssignments])
  have hWeights : f 110022=virtualWeights (s.indices 0) := by
    simpa only [destination,value,hRight,hw,virtualWeights,pow_two] using E (.add 110022 110021 110006)
      (by simp [headerAssignments,layoutAssignments])
  have hArena : f 110023=arenaLength (s.indices 0) := by
    simpa only [destination,value,hWeights,hn,arenaLength] using E (.add 110023 110022 110000)
      (by simp [headerAssignments,layoutAssignments])
  exact ⟨hLeft,hRight,hWeights,hArena⟩

end NLAIndividualAllocatedDirectionsState
end
