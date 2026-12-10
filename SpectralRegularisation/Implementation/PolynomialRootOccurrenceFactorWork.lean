module

public import SpectralRegularisation.Implementation.PolynomialRootEnumerationWork

@[expose] public section

/-! AI exposing the actual root-occurrence equivalence used in FTA factors. -/
noncomputable section
namespace NLAPolynomialRootOccurrenceFactor
open scoped BigOperators
open Polynomial

theorem root_occurrence_factorization (F : Polynomial ℂ) (e : Fin F.natDegree ≃ F.roots) :
    F=Polynomial.C F.leadingCoeff*∏ i, (Polynomial.X-Polynomial.C ((e i : F.roots):ℂ)) := by
  classical
  have hprod : (F.roots.map (fun z => Polynomial.X-Polynomial.C z)).prod=
      ∏ z : F.roots, (Polynomial.X-Polynomial.C (z:ℂ)) := by
    rw [← Multiset.map_univ F.roots (fun z : ℂ => Polynomial.X-Polynomial.C z)]
    rfl
  have henum : (∏ z : F.roots, (Polynomial.X-Polynomial.C (z:ℂ)))=
      ∏ i, (Polynomial.X-Polynomial.C ((e i : F.roots):ℂ)) := by
    exact (Fintype.prod_equiv e _ _ (fun i => rfl)).symm
  have h := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p:=F) (IsAlgClosed.card_roots_eq_natDegree (p:=F))).symm
  rwa [hprod,henum] at h

theorem exists_root_occurrence_factorization (F : Polynomial ℂ) :
    ∃ e : Fin F.natDegree ≃ F.roots,
      F=Polynomial.C F.leadingCoeff*∏ i, (Polynomial.X-Polynomial.C ((e i : F.roots):ℂ)) := by
  classical
  have hc : Fintype.card F.roots=F.natDegree := by
    rw [Multiset.card_coe,IsAlgClosed.card_roots_eq_natDegree]
  let e : Fin F.natDegree ≃ F.roots := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨e,root_occurrence_factorization F e⟩

end NLAPolynomialRootOccurrenceFactor
end
