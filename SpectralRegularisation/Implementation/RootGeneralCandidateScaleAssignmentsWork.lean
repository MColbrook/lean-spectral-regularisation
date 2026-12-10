module

public import SpectralRegularisation.Implementation.RootStoredColumnDivisionExecutionWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Publish the dimensions and computed cofactor and estimate pointers for a
rectangular column division. Each assignment uses a natural-number register. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open DeterministicSpectralRegularisation NLANaturalIndexCode

def scaleAssignments : List Assignment := [.literal 125090 0,
  .add 125000 1 125090,.add 125001 0 125090,
  .add 125002 113711 125090,.add 125003 91090 125090]

theorem scale_length : scaleAssignments.length=5 := by decide

theorem scale_index (a : MachineState) (i : ℕ) (hi : i<125000 ∨ 125091 ≤ i) :
    (run scaleAssignments a).indices i=a.indices i := by
  apply run_index_outside
  intro e he
  have hb : ∀ k ∈ scaleAssignments,125000 ≤ destination k ∧ destination k ≤ 125090 := by decide
  have := hb e he
  omega

theorem scale_inputs (a : MachineState) :
    NLARootStoredColumnDivision.Inputs (a.indices 1) (a.indices 0)
      (a.indices 113711) (a.indices 91090) (run scaleAssignments a) := by
  let f:=(run scaleAssignments a).indices
  have eqs:=NLANaturalIndexSSA.run_equations scaleAssignments (by decide) a
  have hz : f 125090=0 := eqs (.literal 125090 0) (by decide)
  have word (d i : ℕ) (hi : i<125000) (hm : Assignment.add d i 125090 ∈ scaleAssignments) :
      f d=a.indices i := by
    have h:=eqs (.add d i 125090) hm
    change f d=f i+f 125090 at h
    rw [hz,Nat.add_zero] at h
    exact h.trans (scale_index a i (Or.inl hi))
  exact ⟨word _ _ (by decide) (by decide),word _ _ (by decide) (by decide),
    word _ _ (by decide) (by decide),word _ _ (by decide) (by decide)⟩

end NLARootGeneralCandidate
end
