module


public import SpectralRegularisation.Implementation.RootSeedPhysicalGramMathWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyCoordinatePrefix
open InnerProductSpace NLARootSeedGramSchmidt
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Locality of Mathlib's Gram--Schmidt recurrence on an ordered finite family. -/
theorem gram_prefix {n : ℕ} (f g : Fin n → E) (j : Fin n) (same : ∀ i, i≤j → f i=g i) :
    gramSchmidt ℂ f j=gramSchmidt ℂ g j := by
  induction j using (wellFounded_lt (α := Fin n)).induction with
  | h j ih =>
    rw [gramSchmidt_def, gramSchmidt_def]
    rw [same j le_rfl]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hij : i<j := Finset.mem_Iio.mp hi
    rw [ih i hij (fun t ht=>same t (ht.trans hij.le))]

theorem scaled_prefix {n : ℕ} (f g : Fin n → E) (c d : Fin n → ℂ) (j : Fin n)
    (same : ∀ i,i≤j → f i=g i) (sc : c j=d j) :
    scaledGram f c j=scaledGram g d j := by
  simp only [scaledGram,gram_prefix f g j same,sc]

theorem scaled_before_write {n : ℕ} (f : Fin n → E) (c : Fin n → ℂ) (j i : Fin n)
    (v : E) (hi : i<j) : scaledGram (Function.update f j v) c i=scaledGram f c i := by
  apply scaled_prefix _ _ _ _ i _ rfl
  intro t ht
  exact Function.update_of_ne (ne_of_lt (lt_of_le_of_lt ht hi)) _ _

end NLARootAssemblyCoordinatePrefix
end
