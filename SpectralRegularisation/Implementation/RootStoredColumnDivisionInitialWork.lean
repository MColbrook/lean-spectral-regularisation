module

public import SpectralRegularisation.Implementation.RootStoredColumnDivisionDataWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootStoredColumnDivision
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem initial_safe : NLANaturalIndexSSA.Safe initialAssignments := by decide

theorem initial_writes : ∀ a ∈ initialAssignments,
    (125004 ≤ destination a ∧ destination a < 125200) ∨
    (3200 ≤ destination a ∧ destination a < 3204) := by decide

theorem initial_frame_index (s : MachineState) (i : ℕ)
    (hi : i < 125004 ∨ 125200 ≤ i) (hj : i < 3200 ∨ 3204 ≤ i) :
    (run initialAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  rcases initial_writes a ha with h|h <;> omega

theorem initial_cache {r c src fac : ℕ} (s : MachineState) (hi : Inputs r c src fac s) :
    Cache r c src fac s (run initialAssignments s) := by
  let f := (run initialAssignments s).indices
  have eqn (a : Assignment) (ha : a ∈ initialAssignments) : f (destination a)=value a f :=
    NLANaturalIndexSSA.run_equations _ initial_safe s a ha
  have hz : f 125090=0 := eqn (.literal 125090 0) (by decide)
  have ht : f 125092=2 := eqn (.literal 125092 2) (by decide)
  have hInputs : Inputs r c src fac (run initialAssignments s) := by
    constructor
    · exact (initial_frame_index s 125000 (Or.inl (by decide)) (Or.inr (by decide))).trans hi.rows_eq
    · exact (initial_frame_index s 125001 (Or.inl (by decide)) (Or.inr (by decide))).trans hi.cols_eq
    · exact (initial_frame_index s 125002 (Or.inl (by decide)) (Or.inr (by decide))).trans hi.source_eq
    · exact (initial_frame_index s 125003 (Or.inl (by decide)) (Or.inr (by decide))).trans hi.factors_eq
  have hs (d i : ℕ) (hm : (d,i) ∈ cacheMap) : f d=s.indices i := by
    have ha : Assignment.add d i 125090 ∈ initialAssignments := by
      unfold initialAssignments
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨(d,i),hm,rfl⟩
    have h := eqn _ ha
    change f d=f i+f 125090 at h
    rw [hz,Nat.add_zero] at h
    have hRange : ∀ p ∈ cacheMap,p.2 < 3200 ∨ 3204 ≤ p.2 ∧ p.2 < 125000 := by decide
    have hI := hRange (d,i) hm
    change i < 3200 ∨ 3204 ≤ i ∧ i < 125000 at hI
    exact h.trans (initial_frame_index s i (by omega) (by omega))
  have hf : f 125031=s.indices 31 := hs _ _ (by decide)
  have hr : f 125000=r := hInputs.rows_eq
  have hc : f 125001=c := hInputs.cols_eq
  have hrc : f 125004=r*c := by simpa only [destination,value,hr,hc] using eqn (.mul 125004 125000 125001) (by decide)
  have hp : f 125005=2*(r*c) := by simpa only [destination,value,hrc,ht,Nat.mul_comm] using eqn (.mul 125005 125004 125092) (by decide)
  have h2c : f 125006=2*c := by simpa only [destination,value,hc,ht,Nat.mul_comm] using eqn (.mul 125006 125001 125092) (by decide)
  have h2r : f 125007=2*r := by simpa only [destination,value,hr,ht,Nat.mul_comm] using eqn (.mul 125007 125000 125092) (by decide)
  have hT : f 125020=s.indices 31+2*c := by simpa only [destination,value,hf,h2c] using eqn (.add 125020 125031 125006) (by decide)
  have hE : f 125021=s.indices 31+2*c+2*(r*c) := by simpa only [destination,value,hT,hp] using eqn (.add 125021 125020 125005) (by decide)
  have hG : f 125022=outputBase r c (s.indices 31) := by simpa only [destination,value,hE,h2r,outputBase] using eqn (.add 125022 125021 125007) (by decide)
  have hEnd : f 125023=endBase r c (s.indices 31) := by simpa only [destination,value,hG,hp,endBase] using eqn (.add 125023 125022 125005) (by decide)
  exact ⟨hInputs,hs,hz,ht,hrc,hp,h2c,h2r,hT,hE,hG,hEnd⟩

end NLARootStoredColumnDivision
end
