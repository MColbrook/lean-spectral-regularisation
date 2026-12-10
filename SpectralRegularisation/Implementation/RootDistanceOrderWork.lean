module

/- Ghost enumeration only: no sorting instruction or supplied root table is
   used by the RAM code. Reuses Kyle Miller's Tuple.sort/monotone_sort from
   pinned Mathlib.Data.Fin.Tuple.Sort (Apache2), and the checked monic-root
   factorization in Solution. Repetitions and empty lists are retained. -/
public import SpectralRegularisation
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

noncomputable section
namespace NLARootDistanceOrder
open Polynomial
open scoped BigOperators

theorem exists_distance_ordered_permutation {m : ℕ} (roots : Fin m → ℂ) (c : ℂ) :
    ∃ e : Equiv.Perm (Fin m), Monotone (fun i => ‖roots (e i)-c‖) := by
  exact ⟨Tuple.sort (fun i => ‖roots i-c‖),Tuple.monotone_sort (fun i => ‖roots i-c‖)⟩

theorem product_permute {m : ℕ} (roots : Fin m → ℂ) (e : Equiv.Perm (Fin m)) :
    (∏ i, (X-C (roots (e i))))=∏ i, (X-C (roots i)) :=
  Equiv.prod_comp e (fun i => X-C (roots i))

theorem exists_distance_ordered_factorization {m : ℕ} (p : ℂ[X]) (roots : Fin m → ℂ) (c : ℂ)
    (hFactor : p=∏ i, (X-C (roots i))) (hUnit : ∀ i, ‖roots i‖ ≤ 1) :
    ∃ a : Fin m → ℂ, p=∏ i, (X-C (a i)) ∧ Monotone (fun i => ‖a i-c‖) ∧
      (∀ i, ‖a i‖ ≤ 1) ∧ ∃ e : Equiv.Perm (Fin m), ∀ i, a i=roots (e i) := by
  obtain ⟨e,hOrder⟩ := exists_distance_ordered_permutation roots c
  exact ⟨fun i => roots (e i),hFactor.trans (product_permute roots e).symm,hOrder,
    fun i => hUnit (e i),e,fun _ => rfl⟩

theorem exists_ordered_unit_disk_factorization {m : ℕ} (p : ℂ[X]) (c : ℂ)
    (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) :
    ∃ a : Fin m → ℂ, p=∏ i, (X-C (a i)) ∧ Monotone (fun i => ‖a i-c‖) ∧ ∀ i, ‖a i‖ ≤ 1 := by
  classical
  obtain ⟨r,hFactor⟩ := NLARootConfiguration.exists_monic_root_factorization p hMonic hDegree
  have hUnit (i : Fin m) : ‖r i‖ ≤ 1 := by
    apply hDisk
    change p.eval (r i)=0
    rw [hFactor,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  obtain ⟨a,hA,hOrder,hUnitA,he⟩ := exists_distance_ordered_factorization p r c hFactor hUnit
  exact ⟨a,hA,hOrder,hUnitA⟩

end NLARootDistanceOrder
end
