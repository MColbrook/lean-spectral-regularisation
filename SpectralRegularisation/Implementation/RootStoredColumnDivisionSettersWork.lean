module

public import SpectralRegularisation.Implementation.RootStoredColumnDivisionDataWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootStoredColumnDivision
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem setters_safe (xs : List Assignment) (hx : xs ∈ [rowAssignments,transposeAssignments,restoreAssignments]) :
    NLANaturalIndexSSA.Safe xs := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> decide

theorem setter_destinations (xs : List Assignment) (hx : xs ∈ [rowAssignments,transposeAssignments,restoreAssignments]) :
    ∀ a ∈ xs,destination a < 90000 ∨ (123000 ≤ destination a ∧ destination a < 123200) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> decide

theorem setter_keep (xs : List Assignment) (hx : xs ∈ [rowAssignments,transposeAssignments,restoreAssignments])
    (s : MachineState) (i : ℕ) (h : 90000 ≤ i) (h' : i < 123000 ∨ 123200 ≤ i) :
    (run xs s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  rcases setter_destinations xs hx a ha with h|h <;> omega

theorem setter_copy {r c src fac : ℕ} {o s : MachineState}
    (h : Cache r c src fac o s) (xs : List Assignment) (hx : xs ∈ [rowAssignments,transposeAssignments,restoreAssignments])
    (d fromIdx : ℕ) (hm : Assignment.add d fromIdx 125090 ∈ xs) (hs : Protected fromIdx) :
    (run xs s).indices d=s.indices fromIdx := by
  have he := NLANaturalIndexSSA.run_equations xs (setters_safe xs hx) s _ hm
  change (run xs s).indices d=(run xs s).indices fromIdx+(run xs s).indices 125090 at he
  unfold Protected at hs
  rw [setter_keep xs hx s fromIdx (by omega) (by omega),
    setter_keep xs hx s 125090 (by decide) (Or.inr (by decide)),h.zero,Nat.add_zero] at he
  exact he

theorem row_inputs {r c src fac : ℕ} {o s : MachineState} (h : Cache r c src fac o s) :
    NLARootStoredRowDivision.Inputs c r (o.indices 31+2*c) fac (run rowAssignments s) := by
  constructor
  · exact (setter_copy h rowAssignments (by simp) 123000 125001 (by decide) (by unfold Protected; decide)).trans h.inputs.cols_eq
  · exact (setter_copy h rowAssignments (by simp) 123001 125000 (by decide) (by unfold Protected; decide)).trans h.inputs.rows_eq
  · exact (setter_copy h rowAssignments (by simp) 123002 125020 (by decide) (by unfold Protected; decide)).trans h.temporary
  · exact (setter_copy h rowAssignments (by simp) 123003 125003 (by decide) (by unfold Protected; decide)).trans h.inputs.factors_eq

theorem transpose_inputs {r c src fac : ℕ} {o s : MachineState} (h : Cache r c src fac o s) :
    NLAOrdinaryRectangularTransposeData.Inputs c r (o.indices 31+2*c) (outputBase r c (o.indices 31))
      (run transposeAssignments s) := by
  constructor
  · exact (setter_copy h transposeAssignments (by simp) 3200 125001 (by decide) (by unfold Protected; decide)).trans h.inputs.cols_eq
  · exact (setter_copy h transposeAssignments (by simp) 3201 125000 (by decide) (by unfold Protected; decide)).trans h.inputs.rows_eq
  · exact (setter_copy h transposeAssignments (by simp) 3202 125020 (by decide) (by unfold Protected; decide)).trans h.temporary
  · exact (setter_copy h transposeAssignments (by simp) 3203 125022 (by decide) (by unfold Protected; decide)).trans h.output

theorem restore_values {r c src fac : ℕ} {o s : MachineState} (h : Cache r c src fac o s) :
    let t:=run restoreAssignments s
    t.indices 0=o.indices 0 ∧ t.indices 1=o.indices 1 ∧ t.indices 2=o.indices 2 ∧
      t.indices 4500=o.indices 4500 ∧ t.indices 31=endBase r c (o.indices 31) ∧
      ∀ i,15 ≤ i → i ≤ 35 → i≠31 → t.indices i=o.indices i := by
  dsimp only
  have copy (d fromIdx : ℕ) (hm : Assignment.add d fromIdx 125090 ∈ restoreAssignments) (hs : Protected fromIdx) :=
    setter_copy h restoreAssignments (by simp) d fromIdx hm hs
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (copy 0 125010 (by decide) (by unfold Protected; decide)).trans (h.saved _ _ (by decide))
  · exact (copy 1 125011 (by decide) (by unfold Protected; decide)).trans (h.saved _ _ (by decide))
  · exact (copy 2 125012 (by decide) (by unfold Protected; decide)).trans (h.saved _ _ (by decide))
  · exact (copy 4500 125045 (by decide) (by unfold Protected; decide)).trans (h.saved _ _ (by decide))
  · exact (copy 31 125023 (by decide) (by unfold Protected; decide)).trans h.finish
  · intro i hi hj hn
    have hm : Assignment.add i (125100+i) 125090 ∈ restoreAssignments := by
      interval_cases i <;> first | decide | omega
    have hs : (125100+i,i) ∈ cacheMap := by interval_cases i <;> decide
    exact (copy i _ hm (by unfold Protected; omega)).trans (h.saved _ _ hs)

end NLARootStoredColumnDivision
end
