module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-! AI multiplicity-preserving selection: finite occurrence subsets give
actual divisors, without assuming distinct complex root values. -/
noncomputable section
namespace NLADerivativeSelectedFactors
open scoped BigOperators

theorem enumerate_selected_factors {ι : Type*} (a : ι → ℂ) (S : Finset ι)
    (k : ℕ) (hcard : S.card=k) :
    ∃ b : Fin k → ℂ, (∀ j, ∃ i ∈ S, b j=a i) ∧
      (∏ j, (Polynomial.X-Polynomial.C (b j)))=
        ∏ i ∈ S, (Polynomial.X-Polynomial.C (a i)) := by
  classical
  have hc : Fintype.card S=k := by simpa using hcard
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq hc).symm
  let b : Fin k → ℂ := fun j => a (e j).val
  refine ⟨b,fun j => ⟨(e j).val,(e j).property,rfl⟩,?_⟩
  calc
    (∏ j, (Polynomial.X-Polynomial.C (b j)))=
        ∏ i : S, (Polynomial.X-Polynomial.C (a i.val)) := by
      exact Fintype.prod_equiv e _ _ (fun j => rfl)
    _ = ∏ i ∈ S, (Polynomial.X-Polynomial.C (a i)) := Finset.prod_coe_sort (s:=S) (f:=fun i => Polynomial.X-Polynomial.C (a i))

theorem selected_factors_dvd {m : ℕ} (p : Polynomial ℂ) (c : ℂ)
    (a : Fin m → ℂ) (hFactor : p=Polynomial.C c*∏ i, (Polynomial.X-Polynomial.C (a i)))
    (S : Finset (Fin m)) : (∏ i ∈ S, (Polynomial.X-Polynomial.C (a i))) ∣ p := by
  have hsub := Finset.prod_dvd_prod_of_subset S Finset.univ
    (fun i => Polynomial.X-Polynomial.C (a i)) (Finset.subset_univ S)
  apply dvd_trans hsub
  refine ⟨Polynomial.C c,?_⟩
  rw [hFactor]
  ring

theorem selected_divisor_enumeration {m : ℕ} (p : Polynomial ℂ) (c : ℂ)
    (a : Fin m → ℂ) (hFactor : p=Polynomial.C c*∏ i, (Polynomial.X-Polynomial.C (a i)))
    (S : Finset (Fin m)) (k : ℕ) (hcard : S.card=k) :
    ∃ b : Fin k → ℂ, (∀ j, ∃ i ∈ S, b j=a i) ∧
      (∏ j, (Polynomial.X-Polynomial.C (b j))) ∣ p := by
  obtain ⟨b,hb,hprod⟩ := enumerate_selected_factors a S k hcard
  refine ⟨b,hb,?_⟩
  rw [hprod]
  exact selected_factors_dvd p c a hFactor S

end NLADerivativeSelectedFactors
end
