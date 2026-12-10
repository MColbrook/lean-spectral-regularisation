module

public import Mathlib.Algebra.Algebra.Rat
public import SpectralRegularisation.Implementation.FormalLogExpWork
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

/-! Exact finite exponential identity. No analytic estimate or machine cost
is asserted. The imported formal-exp specification receives zero new credit. -/
noncomputable section
namespace NLAFiniteFormalExpSum
open PowerSeries Finset NLAFormalLogExp
variable {K : Type*} [Field K] [CharZero K]

def finiteExpPolynomial (n : ℕ) (delta : Polynomial K) : Polynomial K :=
  ∑ j∈range n,Polynomial.C ((j.factorial:K)⁻¹)*delta^j

theorem coeff_pow_vanish (g : K⟦X⟧) (hg : constantCoeff g=0) (i j : ℕ) (hij : i<j) :
    coeff i (g^j)=0 := by
  have hx : (X:K⟦X⟧)∣g := by
    rw [←pow_one (X:K⟦X⟧)]
    apply X_pow_dvd_iff.mpr
    intro k hk
    have : k=0 := by omega
    subst k
    simpa only [coeff_zero_eq_constantCoeff_apply] using hg
  obtain ⟨u,hu⟩:=hx
  have hp : (X:K⟦X⟧)^j∣g^j := ⟨u^j,by rw [hu,mul_pow]⟩
  exact X_pow_dvd_iff.mp hp i hij

theorem expOf_coefficient_finite (n : ℕ) (g : K⟦X⟧) (hg : constantCoeff g=0)
    (i : ℕ) (hi : i<n) :
    coeff i (expOf g)=∑ j∈range n,(j.factorial:K)⁻¹*coeff i (g^j) := by
  have hs : HasSubst g := hasSubst_of_constant_zero g hg
  rw [expOf,coeff_subst' hs]
  have hsupport : Function.support (fun j : ℕ => coeff j (PowerSeries.exp K) • coeff i (g^j)) ⊆
      (range n : Set ℕ) := by
    intro j hj
    by_contra hjn
    have hnj : n≤j := Nat.le_of_not_gt (fun hlt => hjn (mem_range.mpr hlt))
    have hz:=coeff_pow_vanish g hg i j (hi.trans_le hnj)
    change coeff j (PowerSeries.exp K) • coeff i (g^j)≠0 at hj
    exact hj (by simp [hz])
  rw [finsum_eq_sum_of_support_subset _ hsupport]
  apply Finset.sum_congr rfl
  intro j hj
  simp [PowerSeries.coeff_exp,smul_eq_mul,one_div]

theorem trunc_expOf_eq_finite (n : ℕ) (delta : Polynomial K) (hzero : delta.coeff 0=0) :
    PowerSeries.trunc n (expOf (delta:K⟦X⟧))=
      PowerSeries.trunc n (finiteExpPolynomial n delta:K⟦X⟧) := by
  have hg : constantCoeff (delta:K⟦X⟧)=0 := by simpa using hzero
  ext i
  rw [PowerSeries.coeff_trunc,PowerSeries.coeff_trunc]
  by_cases hi : i<n
  · rw [ite_eq_left hi,ite_eq_left hi,expOf_coefficient_finite n _ hg i hi]
    simp [finiteExpPolynomial,←Polynomial.coe_pow,Polynomial.coeff_C_mul]
  · rw [ite_eq_right hi,ite_eq_right hi]

end NLAFiniteFormalExpSum
