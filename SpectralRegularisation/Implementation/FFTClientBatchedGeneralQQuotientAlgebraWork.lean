module

/- Attributed source port of BatchedGeneralQQuotientAlgebraWork; original pinned source SHA256 8b5425218d83dea7d7865ed3d8983996ba3f42167ec537690b88fc1c79fff134. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQLiftAlgebraWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQPreparationAlgebraWork

@[expose] public section

/-! Source identity connecting the executed lift's ordinary prepared rows
to the weighted monic quotients. The prior Newton/reversal algebra is reused
with zero repeated proof credit; this file supplies no new execution trace. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQQuotientAlgebra
open Polynomial NLANewtonReciprocal NLABatchedModularReversal NLABatchedWeightedReversal
open NLABatchedGeneralQOrderLift NLAFFTClientBatchedGeneralQLiftData NLAFFTClientBatchedGeneralQLiftAlgebra
open NLAFFTClientPolynomialCoefficientArrayView NLAFFTClientBatchedCoreHalfSwapCoefficient
open scoped BigOperators

def preparedSum {width rhs : ℕ} (n : ℕ) (Q : ℂ[X])
    (U V : Fin width → ℂ[X]) (W : Fin rhs → ℂ[X]) (j : Fin rhs) : ℂ[X] :=
  ∑ a,(U a).reflect (n-1)*truncate (n-1) (preparedLeft n Q (V a)*preparedRight n (W j))

def weightedQuotient {width rhs : ℕ} (n : ℕ) (Q : ℂ[X])
    (U V : Fin width → ℂ[X]) (W : Fin rhs → ℂ[X]) (j : Fin rhs) : ℂ[X] :=
  (truncate (quotientCount n) (preparedSum n Q U V W j)).reflect (quotientCount n-1)

theorem product_degree_bound (a b : ℕ) (ha : 0<a) (hb : 0<b) (p q : ℂ[X])
    (hp : p.degree<(a:WithBot ℕ)) (hq : q.degree<(b:WithBot ℕ)) :
    (p*q).degree<((a+b-1:ℕ):WithBot ℕ) := by
  by_cases hp0 : p=0
  · simp [hp0]
  by_cases hq0 : q=0
  · simp [hq0]
  have hpn:=NLANewtonDivisionAlgebra.natDegree_lt_of_support a p ha hp
  have hqn:=NLANewtonDivisionAlgebra.natDegree_lt_of_support b q hb hq
  have hMul:=Polynomial.natDegree_mul_le (p:=p) (q:=q)
  apply Polynomial.degree_le_natDegree.trans_lt
  exact_mod_cast (show (p*q).natDegree<a+b-1 by omega)

theorem prepared_sum_degree {width rhs : ℕ} (n : ℕ) (hn : 2≤n) (Q : ℂ[X])
    (U V : Fin width → ℂ[X]) (W : Fin rhs → ℂ[X])
    (hU : ∀ a,(U a).degree<(n:WithBot ℕ)) (j : Fin rhs) :
    (preparedSum n Q U V W j).degree<(quotientCount n:WithBot ℕ) := by
  have hf : ∀ a : Fin width,
      ((U a).reflect (n-1)*truncate (n-1) (preparedLeft n Q (V a)*preparedRight n (W j))).degree<
        (quotientCount n:WithBot ℕ) := by
    intro a
    have hu:=NLANewtonDivisionAlgebra.reflect_support n (U a) (by omega) (hU a)
    have hv:=truncate_degree (n-1) (preparedLeft n Q (V a)*preparedRight n (W j))
    have hi : n+(n-1)-1=quotientCount n := by dsimp only [quotientCount];omega
    simpa only [hi] using product_degree_bound n (n-1) (by omega) (by omega) _ _ hu hv
  have hs : ∀ s : Finset (Fin width),
      (∑ a∈s,(U a).reflect (n-1)*truncate (n-1) (preparedLeft n Q (V a)*preparedRight n (W j))).degree<
        (quotientCount n:WithBot ℕ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt (hf a) ih)
  exact hs Finset.univ

theorem weighted_quotient_eq {width rhs : ℕ} (n : ℕ) (hn : 2≤n) (Q : ℂ[X])
    (U V : Fin width → ℂ[X]) (W : Fin rhs → ℂ[X]) (hQ : Q.Monic) (hQn : Q.natDegree=n)
    (hU : ∀ a,(U a).degree<(n:WithBot ℕ))
    (hV : ∀ a,(V a).degree<(n:WithBot ℕ)) (hW : ∀ j,(W j).degree<(n:WithBot ℕ))
    (j : Fin rhs) : weightedQuotient n Q U V W j=∑ a,U a*((V a*W j)/ₘQ) := by
  have h:=congrFun (weighted_quotients_from_prepared n n hn (by omega) Q U V W hQ hQn hU hV hW) j
  have hi : quotientCount n-1=n+n-3 := by dsimp only [quotientCount];omega
  dsimp only [weightedQuotient]
  rw [truncate_eq_self _ _ (prepared_sum_degree n hn Q U V W hU j),hi]
  exact h.symm

end NLAFFTClientBatchedGeneralQQuotientAlgebra
