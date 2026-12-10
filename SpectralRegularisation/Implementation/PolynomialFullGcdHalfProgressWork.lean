module

public import SpectralRegularisation.Implementation.PolynomialFullGcdHalfPairWork

@[expose] public section

/-! Actual count identities from the matrix/scan client imply the source's
half-size progress; this lemma introduces no execution premise or program. -/

noncomputable section
namespace NLAPolynomialFullGcdHalfProgress
open Polynomial NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdBounds NLAPolynomialFullGcdStep
variable {K : Type*} [Field K]
local instance : DecidableEq K := Classical.decEq K

theorem half_count_progress (f g : K[X]) (hOrder : g.natDegree ≤ f.natDegree) (c d : ℕ)
    (hc : c = (halfPair f g).1.natDegree+1)
    (hd : d = if (halfPair f g).2 = 0 then 0 else (halfPair f g).2.natDegree+1) :
    c ≤ f.natDegree+1 ∧ d ≤ (f.natDegree+1)/2 := by
  constructor
  · have first := partial_first_natDegree_le ((f.natDegree+1)/2) f g hOrder
    change (halfPair f g).1.natDegree ≤ f.natDegree at first
    omega
  · by_cases hz : (halfPair f g).2 = 0
    · simp only [hz,ite_true] at hd
      omega
    · simp only [hz,ite_false] at hd
      have h := continued_size_half f g hz
      simpa only [continuedPair,hd] using h

end NLAPolynomialFullGcdHalfProgress
end
