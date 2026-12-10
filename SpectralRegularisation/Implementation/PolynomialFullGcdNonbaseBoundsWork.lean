module

public import SpectralRegularisation.Implementation.PolynomialFullGcdStepWork
public import SpectralRegularisation.Implementation.PolynomialMatrixJoinWork

@[expose] public section

/-! Support and physical-span facts used by the actual outer continuation.
These facts justify full matrix cropping and preserve all live source words. -/
noncomputable section
namespace NLAPolynomialFullGcdNonbaseBounds
open Polynomial NLAPolynomialHalfGcdAlgebra NLAPolynomialFullGcdStep

theorem continued_support (f g : Polynomial ℂ) (hOrder : g.natDegree ≤ f.natDegree)
    (hD : (halfPair f g).2 ≠ 0) :
    ∀ r < 4,(NLAPolynomialMatrixJoin.entry (continuedTransform f g) r).degree <
      ((f.natDegree+1 : ℕ) : WithBot ℕ) := by
  have h:=NLAPolynomialEuclideanPrefixBound.step_prefix_support ((f.natDegree+1)/2) f g hOrder hD
  change (continuedTransform f g).a.degree < _ ∧ (continuedTransform f g).b.degree < _ ∧
    (continuedTransform f g).c.degree < _ ∧ (continuedTransform f g).d.degree < _ at h
  intro r hr
  interval_cases r
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem continued_support_at_capacity (f g : Polynomial ℂ) (hOrder : g.natDegree ≤ f.natDegree)
    (hD : (halfPair f g).2 ≠ 0) (P : ℕ) (hP : f.natDegree+1 ≤ P) :
    ∀ r < 4,(NLAPolynomialMatrixJoin.entry (continuedTransform f g) r).degree < (P : WithBot ℕ) := by
  intro r hr
  exact lt_of_lt_of_le (continued_support f g hOrder hD r hr) (by exact_mod_cast hP)

theorem half_array_spans (k P E n m : ℕ) (hn : n ≤ P) (hm : m ≤ P) :
    let stride:=(4+67*k)*P
    E+12*P+2*n ≤ E+12*P+4*stride ∧
      E+12*P+2*stride+2*m ≤ E+12*P+4*stride := by
  have hs:=NLAPolynomialMatrixJoin.stride_ge k P
  dsimp only
  omega

theorem division_spans (k N M Q F : ℕ) :
    let qbase:=F+4*M+2*N+2*Q
    let rbase:=F+4*M
    let finish:=F+4*M+2*N+(10+67*k)*Q
    F ≤ finish ∧ qbase+2*Q ≤ finish ∧ rbase+2*N ≤ finish := by
  have amp : 4*Q ≤ (10+67*k)*Q := by nlinarith [Nat.zero_le (k*Q)]
  dsimp only
  omega

theorem division_capacity_upper (N M Q : ℕ) (hN : 0 < N) (hM : M ≤ N)
    (hQ : Q < 2*max 1 (max M (N-(M-1)))) : Q < 2*N := by
  have bound : max 1 (max M (N-(M-1))) ≤ N :=
    max_le (by omega) (max_le hM (Nat.sub_le _ _))
  omega

end NLAPolynomialFullGcdNonbaseBounds
end
