module

public import SpectralRegularisation.Implementation.PolynomialFullGcdApplyExecutionWork

@[expose] public section

/-! Discharges the application scan guards for the actual canonical HGCD
transform. No matrix/output accuracy or runtime hypothesis is introduced. -/

noncomputable section
namespace NLAPolynomialFullGcdHalfPair
open Polynomial NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdLeading NLAPolynomialHalfGcdBounds
open NLAPolynomialFullGcdStep
variable {K : Type*} [Field K]

theorem half_pair_degrees (f g : K[X]) (hOrder : g.natDegree ≤ f.natDegree) :
    (halfPair f g).1.degree < ((f.natDegree+1:ℕ):WithBot ℕ) ∧
      (halfPair f g).2.degree < ((f.natDegree+1:ℕ):WithBot ℕ) := by
  have first := partial_first_natDegree_le ((f.natDegree+1)/2) f g hOrder
  change (halfPair f g).1.natDegree ≤ f.natDegree at first
  have cut : (f.natDegree+1)/2 ≤ f.natDegree := by omega
  constructor
  · exact degree_le_natDegree.trans_lt (by exact_mod_cast (show (halfPair f g).1.natDegree < f.natDegree+1 by omega))
  · rcases half_second_stops f g with hd|hd
    · simp [hd]
    · exact degree_le_natDegree.trans_lt (by exact_mod_cast (show (halfPair f g).2.natDegree < f.natDegree+1 by omega))

theorem half_pair_order (f g : K[X]) : (halfPair f g).2.natDegree ≤ (halfPair f g).1.natDegree := by
  have cut : (f.natDegree+1)/2 ≤ f.natDegree := by omega
  have first := partial_first_natDegree_ge ((f.natDegree+1)/2) f g cut
  change (f.natDegree+1)/2 ≤ (halfPair f g).1.natDegree at first
  rcases half_second_stops f g with hd|hd
  · simp [hd]
  · omega

theorem half_pair_scan_degrees (f g : K[X]) (hOrder : g.natDegree ≤ f.natDegree) :
    (halfPair f g).1.degree < ((2*(f.natDegree+1)-1:ℕ):WithBot ℕ) ∧
      (halfPair f g).2.degree < ((2*(f.natDegree+1)-1:ℕ):WithBot ℕ) := by
  have h := half_pair_degrees f g hOrder
  have grow : (f.natDegree+1:WithBot ℕ) ≤ ((2*(f.natDegree+1)-1:ℕ):WithBot ℕ) := by
    exact_mod_cast (show f.natDegree+1 ≤ 2*(f.natDegree+1)-1 by omega)
  exact ⟨h.1.trans_le grow,h.2.trans_le grow⟩

end NLAPolynomialFullGcdHalfPair
end
