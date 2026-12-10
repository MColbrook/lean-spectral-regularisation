module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Tactic

@[expose] public section

/-! AI mathematical enumeration of all polynomial root occurrences. -/
noncomputable section
namespace NLAPolynomialRootEnumeration
open scoped BigOperators
open Polynomial

theorem exists_root_enumeration (F : Polynomial ℂ) (hF : F≠0) :
    ∃ b : Fin F.natDegree → ℂ, (∀ i, F.IsRoot (b i)) ∧
      F=Polynomial.C F.leadingCoeff*∏ i, (Polynomial.X-Polynomial.C (b i)) := by
  classical
  have hcard : Fintype.card F.roots=F.natDegree := by
    rw [Multiset.card_coe,IsAlgClosed.card_roots_eq_natDegree]
  let e : Fin F.natDegree ≃ F.roots := (Fintype.equivFinOfCardEq hcard).symm
  let b : Fin F.natDegree → ℂ := fun i => (e i : ℂ)
  have hbroot : ∀ i, F.IsRoot (b i) := by
    intro i
    exact (Polynomial.mem_roots hF).mp (Multiset.coe_mem (x:=e i))
  have hprod : (F.roots.map (fun z => Polynomial.X-Polynomial.C z)).prod=
      ∏ z : F.roots, (Polynomial.X-Polynomial.C (z:ℂ)) := by
    rw [← Multiset.map_univ F.roots (fun z : ℂ => Polynomial.X-Polynomial.C z)]
    rfl
  have henum : (∏ z : F.roots, (Polynomial.X-Polynomial.C (z:ℂ)))=
      ∏ i, (Polynomial.X-Polynomial.C (b i)) := by
    exact (Fintype.prod_equiv e (fun i => Polynomial.X-Polynomial.C (b i))
      (fun z => Polynomial.X-Polynomial.C (z:ℂ)) (fun i => rfl)).symm
  refine ⟨b,hbroot,?_⟩
  have h := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p:=F) (IsAlgClosed.card_roots_eq_natDegree (p:=F))).symm
  rwa [hprod,henum] at h

end NLAPolynomialRootEnumeration
end
