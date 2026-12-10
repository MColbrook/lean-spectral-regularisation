module

public import SpectralRegularisation.Implementation.LocalIterationCauchyMatrixDataWork
public import SpectralRegularisation.Implementation.RectangularTileGeometryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyMatrixLayout
open NLALocalIterationCauchyMatrixData

theorem scalar_front_ge (n m B : ℕ) :
    B ≤ NLALocalIterationScalarCauchyJetProgram.finalEnd n m B := by
  have h:=NLALocalIterationCauchyEntryBounds.scalar_layout n m B
  exact h.1.trans ((Nat.le_add_right _ _).trans h.2.2.1)

theorem arenaAfter_ge (n m B count : ℕ) : B ≤ arenaAfter n m B count := by
  induction count with
  | zero => exact le_rfl
  | succ count ih => exact ih.trans (scalar_front_ge n m (arenaAfter n m B count))

theorem arenaAfter_add_ge (n m B count more : ℕ) :
    arenaAfter n m B count ≤ arenaAfter n m B (count+more) := by
  induction more with
  | zero => exact le_rfl
  | succ more ih =>
    exact ih.trans (scalar_front_ge n m (arenaAfter n m B (count+more)))

theorem arenaAfter_mono (n m B : ℕ) {a b : ℕ} (hab : a ≤ b) :
    arenaAfter n m B a ≤ arenaAfter n m B b := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hab
  exact arenaAfter_add_ge n m B a d

/-- Attributed rectangular indexing lemma; no equality of ranks is needed. -/
theorem entry_lt (r s α β : ℕ) (ha : α<s) (hb : β<r) : α*r+β<r*s := by
  simpa only [Nat.mul_comm] using
    NLARectangularTileGeometry.rectangular_index_lt s r α β ha hb

theorem reserved_spans (n r s m B e : ℕ) (he : e<r*s) :
    B ≤ B+2*m*e ∧ B ≤ derivativeBase n r s m B+2*m*e ∧
    B+2*m*e+2*m ≤ derivativeBase n r s m B ∧
    derivativeBase n r s m B+2*m*e+2*m ≤ scratchBase n r s m B ∧
    B+2*m*e+2*m ≤ derivativeBase n r s m B+2*m*e := by
  have hStep:=Nat.mul_le_mul_left (2*m) (Nat.succ_le_iff.mpr he)
  have hSize:=Nat.mul_le_mul_left (2*m) (show 1 ≤ r*s by omega)
  unfold derivativeBase scratchBase
  constructor
  · omega
  constructor
  · omega
  constructor
  · nlinarith only [hStep]
  constructor
  · nlinarith only [hStep]
  · nlinarith only [hSize]

theorem entry_word_lt (r s m α β j : ℕ) (ha : α<s) (hb : β<r) (hj : j<m) :
    entryIndex r m α β j<r*s*m := by
  have he:=Nat.mul_le_mul_left m (Nat.succ_le_iff.mpr (entry_lt r s α β ha hb))
  unfold entryIndex
  nlinarith only [he,hj]

theorem entry_address (B r m α β j : ℕ) :
    B+2*entryIndex r m α β j=B+2*m*(α*r+β)+2*j := by
  unfold entryIndex
  ring

theorem earlier_entry_word (B m e f j : ℕ) (hfe : f<e) (hj : j<m) :
    B+2*(f*m+j)+1<B+2*m*e := by
  have h:=Nat.mul_le_mul_left m (Nat.succ_le_iff.mpr hfe)
  nlinarith only [h,hj]

end NLALocalIterationCauchyMatrixLayout
end

