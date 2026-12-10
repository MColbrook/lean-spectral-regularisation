module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.QuotientProductBFSShapeWork
public import SpectralRegularisation.Implementation.RootQuotientTreeMassWork
public import SpectralRegularisation.Implementation.RootQuotientWordCostWork

@[expose] public section

/-! Pure sums bounding a proposed depth-first traversal's overhead.
These lemmas do not identify any sum with an executed program's clock.
The traversal proof must establish that accounting separately. -/
noncomputable section
set_option autoImplicit false
namespace NLARootQuotientTraversalCost
open scoped BigOperators
open NLAQuotientProductBFSShape

def ordinalEnvelope (h : ℕ) : ℕ :=
  (Finset.range (depth h+1)).sum (fun d : ℕ =>
    levelNodes h d * (Finset.range (transformLength (levelExponent h d))).sum
      (fun q : ℕ => (3*q+4 : ℕ)))

theorem degree_square_le_cube (h : ℕ) : (h+1)^2 ≤ (h+1)^3 := by
  calc
    (h+1)^2 = 1*(h+1)^2 := by ring
    _ ≤ (h+1)*(h+1)^2 := Nat.mul_le_mul_right _ (by omega)
    _ = (h+1)^3 := by ring

theorem pop_envelope_bound (h : ℕ) :
    6*(h+1)*totalNodes h ≤ 12*2^h*(h+1)^3 := by
  calc
    _ ≤ 6*(h+1)*(2*2^h*(h+1)^2) :=
      Nat.mul_le_mul_left _ (total_nodes_bound h)
    _ = 12*2^h*(h+1)^3 := by ring

theorem ordinal_mass_envelope_bound (h : ℕ) :
    16*nodeMass h ≤ 32*2^h*(h+1)^3 := by
  calc
    _ ≤ 16*(2*2^h*(h+1)^2) := Nat.mul_le_mul_left 16 (node_mass_bound h)
    _ = (32*2^h)*(h+1)^2 := by ring
    _ ≤ (32*2^h)*(h+1)^3 := Nat.mul_le_mul_left _ (degree_square_le_cube h)

theorem level_ordinal_envelope_le_mass (h : ℕ) :
    ordinalEnvelope h ≤ 16*nodeMass h := by
  unfold ordinalEnvelope
  calc
    _ ≤ (Finset.range (depth h+1)).sum (fun d : ℕ =>
          levelNodes h d*(16*2^(levelExponent h d))) := by
      exact Finset.sum_le_sum fun d _ =>
        Nat.mul_le_mul_left _ (parent_ordinal_cost _)
    _ = 16*nodeMass h := by
      unfold nodeMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring

theorem level_ordinal_envelope_bound (h : ℕ) :
    ordinalEnvelope h ≤ 32*2^h*(h+1)^3 :=
  (level_ordinal_envelope_le_mass h).trans (ordinal_mass_envelope_bound h)

theorem finite_pop_clock_bound (h E : ℕ) (S : Fin E → ℕ)
    (hE : E ≤ totalNodes h) (hS : ∀ i, S i < 2*(h+1)) :
    (Finset.univ.sum (fun i : Fin E => (3*(S i/2)+6 : ℕ)))
      ≤ 12*2^h*(h+1)^3 := by
  calc
    _ ≤ Finset.univ.sum (fun _ : Fin E => (6*(h+1) : ℕ)) :=
      Finset.sum_le_sum fun i _ => halving_word_clock_bound h (S i) (hS i)
    _ = E*(6*(h+1)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_id]
    _ ≤ (totalNodes h)*(6*(h+1)) := Nat.mul_le_mul_right _ hE
    _ = 6*(h+1)*totalNodes h := by ring
    _ ≤ 12*2^h*(h+1)^3 := pop_envelope_bound h

theorem combined_envelope_bound (h C : ℕ) :
    C*2^h*(h+1)^3 + 6*(h+1)*totalNodes h + ordinalEnvelope h
      ≤ (C+44)*2^h*(h+1)^3 := by
  calc
    _ ≤ C*2^h*(h+1)^3 + 12*2^h*(h+1)^3 + 32*2^h*(h+1)^3 :=
      add_le_add (add_le_add le_rfl (pop_envelope_bound h))
        (level_ordinal_envelope_bound h)
    _ = (C+44)*2^h*(h+1)^3 := by ring

end NLARootQuotientTraversalCost
end
