module

public import SpectralRegularisation.Implementation.MonicQuotientCoefficientErrorWork
public import SpectralRegularisation.Implementation.BrentKungTraceFunctionalWork

@[expose] public section

/-! The inverse jet is constructed, and the actual monic quotient is used.
Root occurrences are ghost factors, with no distinctness hypothesis. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryQuotientPerturbation
open Polynomial NLAPolynomialCoefficientL1 NLAFactorCoefficientGeometry
  NLAFiniteRootInverseCoefficient NLAFiniteNeumannCoefficient
  NLAMonicQuotientCoefficientError NLABrentKungTraceFunctional
open scoped BigOperators

theorem reflect_linear_product {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι→ℂ) :
    Polynomial.reflect s.card (∏ i∈s,(X-C (a i)))=∏ i∈s,(1-C (a i)*X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reflect_one]
  | @insert i s hi ih =>
    have hd : (∏ j∈s,(X-C (a j))).natDegree ≤ s.card := by
      simpa using natDegree_prod_le s (fun j=>X-C (a j))
    simp only [Finset.card_insert_of_notMem hi,Finset.prod_insert hi]
    rw [show s.card+1=1+s.card by omega,
      Polynomial.reflect_mul (F:=1) (G:=s.card) (X-C (a i)) _ (by simp) hd,ih]
    simp [reflect_sub,reflect_C]

theorem rootPolynomial_reverse {k : ℕ} (a : Fin k→ℂ) :
    (rootPolynomial a).reverse=∏ i,(1-C (a i)*X) := by
  rw [Polynomial.reverse,rootPolynomial_natDegree]
  simpa only [rootPolynomial,Finset.card_univ,Fintype.card_fin] using reflect_linear_product Finset.univ a

theorem actual_quotient_error {k n : ℕ} (a : Fin k→ℂ) (b : Fin n→ℂ)
    (ha : ∀ i,‖a i‖ ≤ 1) (hb : ∀ i,‖b i‖ ≤ 1)
    (q : ℂ[X]) (hq : q.Monic) (hqDegree : q.natDegree=k) (e : ℝ)
    (he : 0 ≤ e) (hError : coeffNorm (q-rootPolynomial a) ≤ e)
    (hSmall : e*2^(n+k) ≤ 1/2) :
    coeffNorm ((rootPolynomial a*rootPolynomial b) /ₘ q-rootPolynomial b) ≤ 2^(2*n+k+1)*e := by
  let F:=rootPolynomial a
  let G:=rootPolynomial b
  let Ft:=F.reverse
  let Gt:=G.reverse
  let delta:=q.reverse-Ft
  let I:=rootInverseJet n a
  let H:=I*finiteGeom n (-delta*I)
  have hFND : F.natDegree=k:=rootPolynomial_natDegree a
  have hGND : G.natDegree=n:=rootPolynomial_natDegree b
  have hDeltaEq : delta=Polynomial.reflect k (q-F) := by
    change Polynomial.reflect q.natDegree q-Polynomial.reflect F.natDegree F=Polynomial.reflect k (q-F)
    rw [hqDegree,hFND]
    exact (reflect_sub q F k).symm
  have hDeltaNorm : coeffNorm delta ≤ e := by rw [hDeltaEq,coeffNorm_reflect];exact hError
  have hDeltaZero : delta.coeff 0=0 := by
    change (q.reverse-F.reverse).coeff 0=0
    rw [coeff_sub,NLANewtonReciprocal.monic_reverse_constant q hq,
      NLANewtonReciprocal.monic_reverse_constant F (rootPolynomial_monic a)]
    simp
  have hIInv : PowerSeries.trunc (n+1) ((Ft*I:ℂ[X]):PowerSeries ℂ)=1 := by
    simpa only [Ft,F,I,rootPolynomial_reverse] using rootInverseJet_correct n a
  have hINorm : coeffNorm I ≤ 2^(n+k):=rootInverseJet_norm n a ha
  have hSmall' : coeffNorm (-delta*I) ≤ 1/2 := by
    apply (coeffNorm_mul_le _ _).trans
    rw [coeffNorm_neg]
    exact (mul_le_mul hDeltaNorm hINorm (coeffNorm_nonneg I) he).trans hSmall
  have hHNorm : coeffNorm H ≤ 2*2^(n+k) :=
    (perturbed_inverse_norm n delta I hSmall').trans (mul_le_mul_of_nonneg_left hINorm (by norm_num))
  have hHInv : PowerSeries.trunc (n+1) ((q.reverse*H:ℂ[X]):PowerSeries ℂ)=1 := by
    have h:=perturbed_inverse_jet n Ft delta I hIInv hDeltaZero
    have heq : Ft+delta=q.reverse := by dsimp [delta];ring
    rw [heq] at h
    exact h
  have hGtNorm : coeffNorm Gt ≤ 2^n := by
    simpa only [Gt,Polynomial.reverse,coeffNorm_reflect,G,rootPolynomial] using rootProduct_bound b hb
  have hAF : coeffNorm (Ft-q.reverse) ≤ e := by
    rw [←neg_sub q.reverse Ft,coeffNorm_neg]
    exact hDeltaNorm
  let p:=F*G
  have hpND : p.natDegree=k+n := by
    change (rootPolynomial a*rootPolynomial b).natDegree=k+n
    rw [natDegree_mul (rootPolynomial_monic a).ne_zero (rootPolynomial_monic b).ne_zero,
      rootPolynomial_natDegree,rootPolynomial_natDegree]
  have hpNZ : p≠0:=mul_ne_zero (rootPolynomial_monic a).ne_zero (rootPolynomial_monic b).ne_zero
  have hpDegree : p.degree < ((n+k+1:ℕ):WithBot ℕ) := by
    rw [degree_eq_natDegree hpNZ,hpND]
    exact_mod_cast (show k+n<n+k+1 by omega)
  have hModel : Polynomial.reflect (n+k) p=Ft*Gt := by
    change Polynomial.reflect (n+k) (F*G)=F.reverse*G.reverse
    rw [show n+k=k+n by omega,Polynomial.reflect_mul F G (by omega) (by omega)]
    change Polynomial.reflect k F*Polynomial.reflect n G=
      Polynomial.reflect F.natDegree F*Polynomial.reflect G.natDegree G
    rw [hFND,hGND]
  have hMN : n+k-q.natDegree=n := by omega
  have hGtND : Gt.natDegree ≤ n := by
    change (Polynomial.reflect G.natDegree G).natDegree ≤ n
    exact natDegree_reflect_le.trans (by rw [hGND];simp)
  have hGtDegree : Gt.degree < ((n+k-q.natDegree+1:ℕ):WithBot ℕ) := by
    rw [hMN]
    exact lt_of_le_of_lt (degree_le_of_natDegree_le hGtND) (by exact_mod_cast Nat.lt_succ_self n)
  have hInvCut : PowerSeries.trunc (n+k-q.natDegree+1) ((q.reverse*H:ℂ[X]):PowerSeries ℂ)=1 := by
    rw [hMN]
    exact hHInv
  have hQ:=actual_monic_quotient_error (n+k) p q Ft Gt H hq (by omega) hpDegree hModel hGtDegree hInvCut
  rw [hMN] at hQ
  have hReflectGt : Polynomial.reflect n Gt=G := by
    change Polynomial.reflect n (Polynomial.reflect G.natDegree G)=G
    rw [hGND,reflect_reflect]
  rw [hReflectGt] at hQ
  apply hQ.trans
  calc
    coeffNorm (Ft-q.reverse)*coeffNorm Gt*coeffNorm H ≤ e*2^n*(2*2^(n+k)) :=
      mul_le_mul (mul_le_mul hAF hGtNorm (coeffNorm_nonneg Gt) he) hHNorm (coeffNorm_nonneg H) (by positivity)
    _=2^(2*n+k+1)*e := by
      rw [show 2*n+k+1=n+(1+(n+k)) by omega]
      simp only [pow_add,pow_one]
      ring

theorem product_residual_bound (F G q Q : ℂ[X]) (e E A B : ℝ)
    (he : 0 ≤ e) (hE : 0 ≤ E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : coeffNorm F ≤ A) (hG : coeffNorm G ≤ B)
    (hError : coeffNorm (q-F) ≤ e) (hQuotient : coeffNorm (Q-G) ≤ E) :
    coeffNorm (F*G-q*Q) ≤ e*B+(A+e)*E := by
  have hEq : F*G-q*Q=(F-q)*G+q*(G-Q) := by ring
  have hFactor : coeffNorm (F-q) ≤ e := by rw [←neg_sub q F,coeffNorm_neg];exact hError
  have hCo : coeffNorm (G-Q) ≤ E := by rw [←neg_sub Q G,coeffNorm_neg];exact hQuotient
  have hq : coeffNorm q ≤ A+e := by
    have heq : q=F+(q-F) := by ring
    rw [heq]
    exact (coeffNorm_add_le _ _).trans (add_le_add hF hError)
  rw [hEq]
  exact (coeffNorm_add_le _ _).trans (add_le_add
    ((coeffNorm_mul_le _ _).trans (mul_le_mul hFactor hG (coeffNorm_nonneg G) he))
    ((coeffNorm_mul_le _ _).trans (mul_le_mul hq hCo (coeffNorm_nonneg _) (by positivity))))

end NLABalancedRecoveryQuotientPerturbation
end
