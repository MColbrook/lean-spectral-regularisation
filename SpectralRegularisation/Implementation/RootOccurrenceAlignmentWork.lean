module

public import SpectralRegularisation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

/-! Align ghost root occurrences from independently ordered factorizations.
Repeated roots and the empty case are retained. This is proof-side matching,
not a runtime sorting or root oracle. Reused pinned Mathlib proofs include
Polynomial.roots_prod/roots_X_sub_C (Roots.lean, Chris Hughes, Johannes Hoelzl,
Kim Morrison, Jens Wagemaker and Johan Commelin), Equiv.ofFiberEquiv and its
map theorem (Equiv/Basic.lean, Leonardo de Moura and Mario Carneiro), and
Fintype.equivOfCardEq/card_subtype and Multiset.count_map. Apache 2.0;
the exact Mathlib commit is recorded in the project manifest. -/
noncomputable section
namespace NLARootOccurrenceAlignment
open Polynomial
open scoped BigOperators

theorem roots_product_multiset {m : ℕ} (a : Fin m → ℂ) :
    (∏ i, (X-C (a i))).roots=(Finset.univ : Finset (Fin m)).val.map a := by
  classical
  rw [Polynomial.roots_prod]
  · simp_rw [Polynomial.roots_X_sub_C]
    rw [Multiset.bind_singleton]
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero (a i))

theorem equal_root_multisets {m : ℕ} (p : ℂ[X]) (a b : Fin m → ℂ)
    (ha : p=∏ i, (X-C (a i))) (hb : p=∏ i, (X-C (b i))) :
    (Finset.univ : Finset (Fin m)).val.map a=(Finset.univ : Finset (Fin m)).val.map b := by
  rw [← roots_product_multiset a,← roots_product_multiset b,← ha,← hb]

theorem fiber_card_eq_count {m : ℕ} (a : Fin m → ℂ) (z : ℂ) :
    Fintype.card {i : Fin m // a i=z}=((Finset.univ : Finset (Fin m)).val.map a).count z := by
  classical
  rw [Multiset.count_map,Fintype.card_subtype]
  simp only [← Finset.filter_val,eq_comm,Finset.card]

theorem exists_occurrence_permutation {m : ℕ} (p : ℂ[X]) (a b : Fin m → ℂ)
    (ha : p=∏ i, (X-C (a i))) (hb : p=∏ i, (X-C (b i))) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, a (e i)=b i := by
  classical
  have hRoots:=equal_root_multisets p a b ha hb
  have hCard (z : ℂ) : Fintype.card {i : Fin m // b i=z}=Fintype.card {i : Fin m // a i=z} := by
    rw [fiber_card_eq_count b z,fiber_card_eq_count a z,hRoots]
  let fibers : ∀ z : ℂ, {i : Fin m // b i=z} ≃ {i : Fin m // a i=z} :=
    fun z => Fintype.equivOfCardEq (hCard z)
  exact ⟨Equiv.ofFiberEquiv fibers,Equiv.ofFiberEquiv_map fibers⟩

theorem transport_injective_occurrences {m r : ℕ} (p : ℂ[X]) (a b : Fin m → ℂ)
    (ha : p=∏ i, (X-C (a i))) (hb : p=∏ i, (X-C (b i)))
    (P : ℂ → Prop) (f : Fin r → Fin m) (hf : Function.Injective f)
    (hP : ∀ j, P (b (f j))) :
    ∃ g : Fin r → Fin m, Function.Injective g ∧ ∀ j, P (a (g j)) := by
  obtain ⟨e,he⟩:=exists_occurrence_permutation p a b ha hb
  refine ⟨fun j => e (f j),e.injective.comp hf,?_⟩
  intro j
  rw [he (f j)]
  exact hP j

theorem root_predicate_equiv {m : ℕ} (p : ℂ[X]) (a b : Fin m → ℂ)
    (ha : p=∏ i, (X-C (a i))) (hb : p=∏ i, (X-C (b i))) (P : ℂ → Prop) :
    Nonempty ({i : Fin m // P (b i)} ≃ {i : Fin m // P (a i)}) := by
  obtain ⟨e,he⟩:=exists_occurrence_permutation p a b ha hb
  exact ⟨Equiv.subtypeEquiv e (fun i => by simp only [he i])⟩

theorem root_predicate_card_eq {m : ℕ} (p : ℂ[X]) (a b : Fin m → ℂ)
    (ha : p=∏ i, (X-C (a i))) (hb : p=∏ i, (X-C (b i))) (P : ℂ → Prop) :
    Nat.card {i : Fin m // P (b i)}=Nat.card {i : Fin m // P (a i)} := by
  obtain ⟨e⟩:=root_predicate_equiv p a b ha hb P
  exact Nat.card_congr e

theorem forall_root_predicate_iff {m : ℕ} (p : ℂ[X]) (a b : Fin m → ℂ)
    (ha : p=∏ i, (X-C (a i))) (hb : p=∏ i, (X-C (b i))) (P : ℂ → Prop) :
    (∀ i, P (a i)) ↔ ∀ i, P (b i) := by
  obtain ⟨e,he⟩:=exists_occurrence_permutation p a b ha hb
  constructor
  · intro h i
    rw [← he i]
    exact h (e i)
  · intro h i
    obtain ⟨j,rfl⟩:=e.surjective i
    rw [he j]
    exact h j

end NLARootOccurrenceAlignment
end
