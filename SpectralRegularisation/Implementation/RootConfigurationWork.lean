module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace NLARootConfiguration

open scoped BigOperators
open Polynomial

/-- Full root lists retain repetitions; no simplicity assumption is made.
The construction generalizes the existing charpoly root-list proof, using
Mathlib's algebraic closure and multiset enumeration interfaces. -/
theorem exists_monic_root_factorization {m : ℕ} (p : Polynomial ℂ)
    (hp : p.Monic) (hDegree : p.natDegree = m) :
    ∃ a : Fin m → ℂ, p = ∏ i, (X - C (a i)) := by
  classical
  let roots := p.roots
  have hCard : Fintype.card roots = m := by
    rw [Multiset.card_coe]
    exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans hDegree
  let e : Fin m ≃ roots := (Fintype.equivFinOfCardEq hCard).symm
  refine ⟨fun i => (e i : ℂ), ?_⟩
  calc
    p = (roots.map (fun z => X - C z)).prod :=
      (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    _ = ∏ z : roots, (X - C (z : ℂ)) := by
      rw [← Multiset.map_univ roots (fun z => X - C z)]
      rfl
    _ = ∏ i : Fin m, (X - C (e i : ℂ)) :=
      e.prod_comp (fun z : roots => X - C (z : ℂ)) |>.symm

theorem indexed_product_roots {m : ℕ} (a : Fin m → ℂ) :
    (∏ i, (X - C (a i))).roots =
      (Finset.univ : Finset (Fin m)).val.map a := by
  classical
  rw [Polynomial.roots_prod]
  · simp_rw [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton _ _
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (a i))

theorem equal_products_equal_root_multisets {m : ℕ} (a b : Fin m → ℂ)
    (h : (∏ i, (X - C (a i))) = ∏ i, (X - C (b i))) :
    (Finset.univ : Finset (Fin m)).val.map a =
      (Finset.univ : Finset (Fin m)).val.map b := by
  rw [← indexed_product_roots a, ← indexed_product_roots b, h]

theorem equal_multisets_equal_fiber_card {m : ℕ} (a b : Fin m → ℂ)
    (h : (Finset.univ : Finset (Fin m)).val.map a =
      (Finset.univ : Finset (Fin m)).val.map b) (z : ℂ) :
    Fintype.card {i // a i = z} = Fintype.card {i // b i = z} := by
  classical
  have hc := congrArg (Multiset.count z) h
  simp only [Multiset.count_map] at hc
  simpa only [Fintype.card_subtype, Finset.card_def, Finset.filter_val,
    eq_comm] using hc

/-- Equality of the full products provides an exact permutation, including
zero roots and repeated roots. This is an existence lemma, not an algorithm. -/
theorem equal_products_permutation {m : ℕ} (a b : Fin m → ℂ)
    (h : (∏ i, (X - C (a i))) = ∏ i, (X - C (b i))) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, b (e i) = a i := by
  classical
  let fiber : ∀ z : ℂ, {i // a i = z} ≃ {i // b i = z} := fun z =>
    Fintype.equivOfCardEq (equal_multisets_equal_fiber_card a b
      (equal_products_equal_root_multisets a b h) z)
  exact ⟨Equiv.ofFiberEquiv fiber, Equiv.ofFiberEquiv_map fiber⟩

end NLARootConfiguration
