module

public import SpectralRegularisation.Implementation.NewtonDivisionAlgebraWork
public import SpectralRegularisation.Implementation.BrentKungTraceFunctionalWork
public import SpectralRegularisation.Implementation.BrentKungPowerTableAlgebraWork

@[expose] public section

/-! Finite reversed-polynomial identities for the Laurent rows used in
Brent–Kung projection. Monicity gives the reciprocal's nonzero constant.
This formal-series reciprocal is distinct from an inverse modulo M. -/

noncomputable section
namespace NLABrentKungLaurentAlgebra
open Polynomial NLANewtonReciprocal NLANewtonDivisionAlgebra
open scoped BigOperators
variable {K : Type*} [Field K]

theorem natDegree_le_pred (e : ℕ) (p : K[X]) (he : 0<e)
    (hp : p.degree<(e : WithBot ℕ)) : p.natDegree≤e-1 := by
  have h := natDegree_lt_of_support e p he hp
  omega

theorem reflect_padding (e : ℕ) (p : K[X]) (he : 0<e)
    (hp : p.degree<(e : WithBot ℕ)) :
    reflect (2*e-1) p=X^e*reflect (e-1) p := by
  have h := reflect_mul p (1 : K[X]) (natDegree_le_pred e p he hp)
    (show (1 : K[X]).natDegree≤e by simp)
  rw [show e-1+e=2*e-1 by omega] at h
  have hOne : reflect e (1 : K[X])=X^e := by simpa using reflect_C (1:K) e
  simpa only [mul_one,hOne,mul_comm] using h

theorem reflect_product (e : ℕ) (A p : K[X]) (he : 0<e)
    (hA : A.degree<(e : WithBot ℕ)) (hp : p.degree<(e : WithBot ℕ)) :
    reflect (2*e-1) (A*p)=X*(reflect (e-1) A*reflect (e-1) p) := by
  have hAN := natDegree_le_pred e A he hA
  have hPN := natDegree_le_pred e p he hp
  have hH : (A*p).natDegree≤(e-1)+(e-1) :=
    (natDegree_mul_le : (A*p).natDegree≤A.natDegree+p.natDegree).trans (Nat.add_le_add hAN hPN)
  have hPad := reflect_mul (A*p) (1 : K[X]) hH (show (1 : K[X]).natDegree≤1 by simp)
  rw [show (e-1)+(e-1)+1=2*e-1 by omega] at hPad
  have hAP := reflect_mul A p hAN hPN
  have hOne : reflect 1 (1 : K[X])=X := by simpa using reflect_C (1:K) 1
  simpa only [mul_one,hOne,hAP,mul_comm] using hPad

theorem reflected_division (e : ℕ) (H M : K[X]) (he : 0<e) (hM : M.Monic)
    (hDegree : M.natDegree=e) (hH : H.degree<((2*e : ℕ) : WithBot ℕ)) :
    reflect (2*e-1) H=
      M.reverse*reflect (e-1) (H/ₘM)+X^e*reflect (e-1) (H%ₘM) := by
  have hQ : (H/ₘM).degree<(e : WithBot ℕ) := by
    have h := quotient_support (2*e) H M hM (by omega) hH
    simpa only [hDegree,show 2*e-e=e by omega] using h
  have hR : (H%ₘM).degree<(e : WithBot ℕ) := by
    have h := degree_modByMonic_lt H hM
    simpa only [degree_eq_natDegree hM.ne_zero,hDegree] using h
  have hId : H=M*(H/ₘM)+(H%ₘM) := by
    simpa only [add_comm] using (modByMonic_add_div H M).symm
  conv_lhs => rw [hId,reflect_add]
  have hProduct := reflect_mul M (H/ₘM) hDegree.le (natDegree_le_pred e _ he hQ)
  rw [show e+(e-1)=2*e-1 by omega] at hProduct
  rw [hProduct,reflect_padding e _ he hR]
  simp only [reverse,hDegree]

theorem laurent_coefficient_remainder (e : ℕ) (H M : K[X]) (he : 0<e) (hM : M.Monic)
    (hDegree : M.natDegree=e) (hH : H.degree<((2*e : ℕ) : WithBot ℕ)) :
    (reflect (2*e-1) H*inverseAt M.reverse (e+1)).coeff e=(H%ₘM).coeff (e-1) := by
  let Q := reflect (e-1) (H/ₘM)
  let R := reflect (e-1) (H%ₘM)
  have hId : reflect (2*e-1) H=M.reverse*Q+X^e*R := reflected_division e H M he hM hDegree hH
  have hX : (X : K[X])∣1-M.reverse := by
    apply X_dvd_iff.mpr
    simp only [coeff_sub,coeff_one_zero,monic_reverse_constant M hM,sub_self]
  obtain ⟨u,hu⟩ := hX
  have hDifference : (X : K[X])^(e+1)∣reflect (2*e-1) H-M.reverse*(Q+X^e*R) := by
    refine ⟨R*u,?_⟩
    calc
      _ = X^e*R*(1-M.reverse) := by rw [hId];ring
      _ = X^(e+1)*(R*u) := by rw [hu,pow_succ];ring
  have hAction := reciprocal_action (e+1) M.reverse (inverseAt M.reverse (e+1))
    (reflect (2*e-1) H) (Q+X^e*R) (monic_reverse_inverseAt_precision M hM (e+1)) hDifference
  have hCoeff := congrArg (fun p : K[X] => p.coeff e) hAction
  rw [truncate_coeff_below (e+1) _ e (by omega),truncate_coeff_below (e+1) _ e (by omega)] at hCoeff
  have hQSupport : (H/ₘM).degree<(e : WithBot ℕ) := by
    have h := quotient_support (2*e) H M hM (by omega) hH
    simpa only [hDegree,show 2*e-e=e by omega] using h
  have hQZero : Q.coeff e=0 := coeff_eq_zero_of_degree_lt (reflect_support e _ he hQSupport)
  rw [coeff_add,hQZero,zero_add] at hCoeff
  have hXCoeff : (X^e*R).coeff e=R.coeff 0 := by simpa using coeff_X_pow_mul R e 0
  rw [hXCoeff] at hCoeff
  simpa only [R,coeff_reflect,revAt_zero] using hCoeff

def laurentRow (e : ℕ) (A M : K[X]) : K[X] :=
  reflect (e-1) A*inverseAt M.reverse (e+1)

theorem product_remainder_pairing (e : ℕ) (A p M : K[X]) (he : 0<e) (hM : M.Monic)
    (hDegree : M.natDegree=e) (hA : A.degree<(e : WithBot ℕ)) (hp : p.degree<(e : WithBot ℕ)) :
    ((A*p)%ₘM).coeff (e-1)=(laurentRow e A M*reflect (e-1) p).coeff (e-1) := by
  have hN : (A*p).natDegree≤(e-1)+(e-1) :=
    (natDegree_mul_le : (A*p).natDegree≤A.natDegree+p.natDegree).trans
      (Nat.add_le_add (natDegree_le_pred e A he hA) (natDegree_le_pred e p he hp))
  have hH : (A*p).degree<((2*e : ℕ) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast (show (A*p).natDegree<2*e by omega))
  have h := laurent_coefficient_remainder e (A*p) M he hM hDegree hH
  rw [reflect_product e A p he hA hp] at h
  have hRearrange : X*(reflect (e-1) A*reflect (e-1) p)*inverseAt M.reverse (e+1)=
      X*(laurentRow e A M*reflect (e-1) p) := by unfold laurentRow;ring
  rw [hRearrange] at h
  have hCoeff : (X*(laurentRow e A M*reflect (e-1) p)).coeff e=
      (laurentRow e A M*reflect (e-1) p).coeff (e-1) := by
    simpa only [show e-1+1=e by omega] using coeff_X_mul (laurentRow e A M*reflect (e-1) p) (e-1)
  exact h.symm.trans hCoeff

theorem reflected_pairing (e : ℕ) (p row : K[X]) (he : 0<e) :
    (row*reflect (e-1) p).coeff (e-1)=∑ i∈Finset.range e,p.coeff i*row.coeff i := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show (e-1).succ=e by omega]
  apply Finset.sum_congr rfl
  intro i hi
  have hI : i≤e-1 := by have h := Finset.mem_range.mp hi;omega
  rw [coeff_reflect,revAt_le (by omega),Nat.sub_sub_self hI,mul_comm]

theorem traceFunctional_pairing (e : ℕ) (p q M : K[X]) (he : 0<e) (hM : M.Monic)
    (hDegree : M.natDegree=e) (hp : p.degree<(e : WithBot ℕ)) :
    NLABrentKungTraceFunctional.traceFunctional M (p*q)=
      ∑ i∈Finset.range e,p.coeff i*(laurentRow e ((derivative M*q)%M) M).coeff i := by
  let A := (derivative M*q)%M
  have hA : A.degree<(e : WithBot ℕ) := by
    simpa only [degree_eq_natDegree hM.ne_zero,hDegree] using degree_mod_lt (derivative M*q) hM.ne_zero
  have hAMod : A%M=A := (mod_eq_self_iff hM.ne_zero).mpr (degree_mod_lt _ hM.ne_zero)
  have hProduct : (derivative M*(p*q))%M=(A*p)%M := by
    calc
      _=((derivative M*q)*p)%M := by congr 1;ring
      _=((derivative M*q)%M*(p%M))%M := Polynomial.mul_mod _ _ _
      _=(A*p)%M := by simpa only [hAMod] using (Polynomial.mul_mod A p M).symm
  unfold NLABrentKungTraceFunctional.traceFunctional
  rw [hProduct,hDegree,←modByMonic_eq_mod _ hM]
  exact (product_remainder_pairing e A p M he hM hDegree hA hp).trans
    (reflected_pairing e p (laurentRow e A M) he)

theorem traceFunctional_eq_of_remainder_eq (M p q : K[X]) (h : p%M=q%M) :
    NLABrentKungTraceFunctional.traceFunctional M p=NLABrentKungTraceFunctional.traceFunctional M q := by
  unfold NLABrentKungTraceFunctional.traceFunctional
  rw [Polynomial.mul_mod (derivative M) p M,Polynomial.mul_mod (derivative M) q M,h]

/-- Each baby/giant coefficient pairing is the desired power trace. No
distinct-root hypothesis is needed; no trace entry is assumed as input. -/
theorem baby_giant_pairing (e k a j : ℕ) (s M : K[X]) (he : 0<e) (hM : M.Monic)
    (hDegree : M.natDegree=e) :
    NLABrentKungTraceFunctional.traceFunctional M (s^(a+k*j))=
      ∑ i∈Finset.range e,(NLABrentKungPowerTableAlgebra.powerResidue M s a).coeff i*
        (laurentRow e ((derivative M*NLABrentKungPowerTableAlgebra.powerResidue M (s^k) j)%M) M).coeff i := by
  let p := NLABrentKungPowerTableAlgebra.powerResidue M s a
  let q := NLABrentKungPowerTableAlgebra.powerResidue M (s^k) j
  have hMod : (s^(a+k*j))%M=(p*q)%M := by
    change _=((s^a%M)*((s^k)^j%M))%M
    rw [←Polynomial.mul_mod,←pow_mul,←pow_add]
  have hTrace := traceFunctional_eq_of_remainder_eq M (s^(a+k*j)) (p*q) hMod
  exact hTrace.trans (traceFunctional_pairing e p q M he hM hDegree
    (NLABrentKungPowerTableAlgebra.powerResidue_support e a M s hM hDegree))

theorem baby_giant_root_sums {e : ℕ} (roots : Fin e → K) (s : K[X]) (k a j : ℕ) (he : 0<e) :
    (∑ i∈Finset.range e,
      (NLABrentKungPowerTableAlgebra.powerResidue (NLABrentKungTraceFunctional.rootPolynomial roots) s a).coeff i*
      (laurentRow e ((derivative (NLABrentKungTraceFunctional.rootPolynomial roots)*
        NLABrentKungPowerTableAlgebra.powerResidue (NLABrentKungTraceFunctional.rootPolynomial roots) (s^k) j)%
        NLABrentKungTraceFunctional.rootPolynomial roots) (NLABrentKungTraceFunctional.rootPolynomial roots)).coeff i)=
      ∑ r,(s.eval (roots r))^(a+k*j) := by
  rw [←baby_giant_pairing e k a j s (NLABrentKungTraceFunctional.rootPolynomial roots) he
    (NLABrentKungTraceFunctional.rootPolynomial_monic roots) (NLABrentKungTraceFunctional.rootPolynomial_natDegree roots),
    NLABrentKungTraceFunctional.traceFunctional_rootPolynomial]
  simp only [eval_pow]

end NLABrentKungLaurentAlgebra
