module

public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateCodeWork
public import SpectralRegularisation.Implementation.NaturalIndexSSACompatibilityWork

@[expose] public section

/-! The actual fixed header computes every complex-update buffer and saves
all shared ABI cells. No cache, layout, scalar or prepared-array promise
is an input to the final caller. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualComplexRankOneUpdateState
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
  NLAIndividualComplexRankOneUpdateCode

def headerState (q R : ℕ) (s : MachineState) : MachineState :=
  run (headerAssignments q R) {s with pc:=0}

theorem header_safe (q R : ℕ) : Safe (headerAssignments q R) := by
  apply NLANaturalIndexSSACompatibility.safe_of_graph_eq (headerAssignments q R) (headerAssignments 0 0)
  · rfl
  · decide +kernel

theorem header_write_regions (q R : ℕ) : (headerAssignments q R).all (fun a=>decide
    (111000 ≤ destination a ∧ destination a < 112000 ∧
      destination a≠111001 ∧ destination a≠111002 ∧
      destination a≠111003 ∧ destination a≠111004))=true := by
  change (headerAssignments 0 0).all (fun a=>decide
    (111000 ≤ destination a ∧ destination a < 112000 ∧
      destination a≠111001 ∧ destination a≠111002 ∧
      destination a≠111003 ∧ destination a≠111004))=true
  decide +kernel

theorem header_index_frame (q R : ℕ) (s : MachineState) (i : ℕ)
    (hi : i < 111000 ∨ 112000 ≤ i ∨ i∈[111001,111002,111003,111004]) :
    (headerState q R s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha he
  have hw:=of_decide_eq_true ((List.all_eq_true.mp (header_write_regions q R)) a ha)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

theorem header_equations (q R : ℕ) (s : MachineState) : ∀ a,a∈headerAssignments q R →
    (headerState q R s).indices (destination a)=value a (headerState q R s).indices :=
  run_equations (headerAssignments q R) (header_safe q R) {s with pc:=0}

theorem header_constants (q R : ℕ) (s : MachineState) :
    (headerState q R s).indices 111900=0 ∧ (headerState q R s).indices 111901=1 := by
  have h:=header_equations q R s
  exact ⟨h (.literal 111900 0) (by simp [headerAssignments]),
    h (.literal 111901 1) (by simp [headerAssignments])⟩

theorem header_copy (q R : ℕ) (s : MachineState) (d source : ℕ)
    (hm : Assignment.add d source 111900 ∈ headerAssignments q R)
    (hs : source < 111000 ∨ 112000 ≤ source ∨ source∈[111001,111002,111003,111004]) :
    (headerState q R s).indices d=s.indices source := by
  have he:=header_equations q R s (.add d source 111900) hm
  change (headerState q R s).indices d=
    (headerState q R s).indices source+(headerState q R s).indices 111900 at he
  rw [(header_constants q R s).1,Nat.add_zero,header_index_frame q R s source hs] at he
  exact he

theorem saved_outside : ∀ e,e∈savedIndices.zipIdx → e.1 < 111000 ∨ 112000 ≤ e.1 := by
  decide +kernel

theorem cache_range : ∀ e,e∈savedIndices.zipIdx → 111500 ≤ 111500+e.2 ∧ 111500+e.2 ≤ 111723 := by
  decide +kernel

theorem header_cache (q R : ℕ) (s : MachineState) (entry : ℕ×ℕ)
    (hm : entry∈savedIndices.zipIdx) :
    (headerState q R s).indices (111500+entry.2)=s.indices entry.1 := by
  have hSave : Assignment.add (111500+entry.2) entry.1 111900 ∈ saveAssignments :=
    List.mem_map.mpr ⟨entry,hm,rfl⟩
  have hMember : Assignment.add (111500+entry.2) entry.1 111900 ∈ headerAssignments q R := by
    simp only [headerAssignments,List.mem_append]
    tauto
  apply header_copy q R s _ _ hMember
  exact (saved_outside entry hm).elim Or.inl (fun h=>Or.inr (Or.inl h))

theorem header_dimensions (q R : ℕ) (s : MachineState) :
    (headerState q R s).indices 111000=s.indices 0 ∧
      (headerState q R s).indices 111005=s.indices 31 ∧
      (headerState q R s).indices 111006=s.indices 0*s.indices 0 ∧
      (headerState q R s).indices 111007=2*(s.indices 0*s.indices 0) ∧
      (headerState q R s).indices 111020=NLARootOldPoleOuterLayout.paddingCost q R := by
  let f:=(headerState q R s).indices
  have E (a : Assignment) (ha : a∈headerAssignments q R) : f (destination a)=value a f :=
    header_equations q R s a ha
  have hn : f 111000=s.indices 0 := header_copy q R s _ _
    (by simp [headerAssignments,layoutAssignments]) (Or.inl (by decide))
  have hB : f 111005=s.indices 31 := header_copy q R s _ _
    (by simp [headerAssignments,layoutAssignments]) (Or.inl (by decide))
  have hN : f 111006=s.indices 0*s.indices 0 := by
    simpa only [destination,value,hn] using E (.mul 111006 111000 111000) (by simp [headerAssignments,layoutAssignments])
  have hW : f 111007=2*(s.indices 0*s.indices 0) := by
    simpa only [destination,value,hN,two_mul] using E (.add 111007 111006 111006) (by simp [headerAssignments,layoutAssignments])
  have hp : f 111020=NLARootOldPoleOuterLayout.paddingCost q R := E
    (.literal 111020 (NLARootOldPoleOuterLayout.paddingCost q R))
    (by simp [headerAssignments,layoutAssignments])
  exact ⟨hn,hB,hN,hW,hp⟩

theorem header_pointers (q R : ℕ) (s : MachineState) :
    (headerState q R s).indices 111010=s.indices 31 ∧
      (headerState q R s).indices 111011=NLARootOldPoleOuterLayout.endPointer q R (s.indices 0) (s.indices 31) ∧
      (headerState q R s).indices 111012=NLARootOldPoleOuterLayout.endPointer q R (s.indices 0) (s.indices 31)+2*(s.indices 0*s.indices 0) ∧
      (headerState q R s).indices 111013=NLARootOldPoleOuterLayout.endPointer q R (s.indices 0) (s.indices 31)+4*(s.indices 0*s.indices 0) ∧
      (headerState q R s).indices 111016=NLAIndividualComplexRankOneUpdateCode.endPointer q R (s.indices 0) (s.indices 31) ∧
      (headerState q R s).indices 111040=s.indices 111004+1 := by
  let f:=(headerState q R s).indices
  have E (a : Assignment) (ha : a∈headerAssignments q R) : f (destination a)=value a f :=
    header_equations q R s a ha
  obtain ⟨hn0,hB0,hN0,hW0,hp0⟩:=header_dimensions q R s
  have hn : f 111000=s.indices 0 := hn0
  have hB : f 111005=s.indices 31 := hB0
  have hN : f 111006=s.indices 0*s.indices 0 := hN0
  have hW : f 111007=2*(s.indices 0*s.indices 0) := hW0
  have hp : f 111020=NLARootOldPoleOuterLayout.paddingCost q R := hp0
  have hz : f 111900=0 := (header_constants q R s).1
  have hOne : f 111901=1 := (header_constants q R s).2
  have h4N : f 111021=4*(s.indices 0*s.indices 0) := by
    have he:=E (.add 111021 111007 111007) (by simp [headerAssignments,layoutAssignments])
    simp only [destination,value,hW] at he
    omega
  have h2n : f 111022=2*s.indices 0 := by
    simpa only [destination,value,hn,two_mul] using E (.add 111022 111000 111000) (by simp [headerAssignments,layoutAssignments])
  have h23 : f 111023=s.indices 31+4*(s.indices 0*s.indices 0) := by
    simpa only [destination,value,hB,h4N] using E (.add 111023 111005 111021) (by simp [headerAssignments,layoutAssignments])
  have h24 : f 111024=s.indices 31+4*(s.indices 0*s.indices 0)+2*s.indices 0 := by
    simpa only [destination,value,h23,h2n] using E (.add 111024 111023 111022) (by simp [headerAssignments,layoutAssignments])
  have hFill : f 111011=NLARootOldPoleOuterLayout.endPointer q R (s.indices 0) (s.indices 31) := by
    simpa only [destination,value,h24,hp,NLARootOldPoleOuterLayout.endPointer] using
      E (.add 111011 111024 111020) (by simp [headerAssignments,layoutAssignments])
  have hP : f 111010=s.indices 31 := by
    simpa only [destination,value,hB,hz,Nat.add_zero] using E (.add 111010 111005 111900) (by simp [headerAssignments,layoutAssignments])
  have hScaled : f 111012=NLARootOldPoleOuterLayout.endPointer q R (s.indices 0) (s.indices 31)+2*(s.indices 0*s.indices 0) := by
    simpa only [destination,value,hFill,hW] using E (.add 111012 111011 111007) (by simp [headerAssignments,layoutAssignments])
  have hUpdated : f 111013=NLARootOldPoleOuterLayout.endPointer q R (s.indices 0) (s.indices 31)+4*(s.indices 0*s.indices 0) := by
    have he:=E (.add 111013 111012 111007) (by simp [headerAssignments,layoutAssignments])
    simp only [destination,value,hScaled,hW] at he
    omega
  have hEnd : f 111016=NLAIndividualComplexRankOneUpdateCode.endPointer q R (s.indices 0) (s.indices 31) := by
    have he:=E (.add 111016 111013 111007) (by simp [headerAssignments,layoutAssignments])
    simp only [destination,value,hUpdated,hW,NLARootOldPoleOuterLayout.endPointer,
      NLAIndividualComplexRankOneUpdateCode.endPointer] at he ⊢
    omega
  have hT : f 111004=s.indices 111004 := header_index_frame q R s 111004 (Or.inr (Or.inr (by simp)))
  have hNext : f 111040=s.indices 111004+1 := by
    simpa only [destination,value,hT,hOne] using E (.add 111040 111004 111901) (by simp [headerAssignments,layoutAssignments])
  exact ⟨hP,hFill,hScaled,hUpdated,hEnd,hNext⟩

end NLAIndividualComplexRankOneUpdateState
end
