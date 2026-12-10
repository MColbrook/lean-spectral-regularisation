module

/- Ghost zero-root partition with multiplicity and inherited root order.
   Reuses pinned Mathlib Finset.orderEmbOfFin/product-complement APIs and
   Polynomial trailing-degree/divisibility APIs (TrailingDegree: Damiano
   Testa, 2020; Div: Chris Hughes et al., Apache2). The exact product-degree
   proof is reused from the earlier GraeffeRootSquaringWork, not reproved.
   These finite sets and root lists are never supplied to the RAM program. -/
public import SpectralRegularisation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

noncomputable section
namespace NLARootZeroSplit
open Polynomial
open scoped BigOperators

def nonzeroIndices {m : ℕ} (z : Fin m → ℂ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => z i ≠ 0)

def zeroIndices {m : ℕ} (z : Fin m → ℂ) : Finset (Fin m) := (nonzeroIndices z)ᶜ
def zeroCount {m : ℕ} (z : Fin m → ℂ) : ℕ := (zeroIndices z).card
def positiveRoots {m : ℕ} (z : Fin m → ℂ) : Fin (nonzeroIndices z).card → ℂ :=
  fun i => z ((nonzeroIndices z).orderEmbOfFin rfl i)
def nonzeroFactor {m : ℕ} (z : Fin m → ℂ) : ℂ[X] :=
  ∏ i, (Polynomial.X-Polynomial.C (positiveRoots z i))
def powerFactor {m : ℕ} (z : Fin m → ℂ) (N : ℕ) : ℂ[X] :=
  ∏ i, (Polynomial.X-Polynomial.C (positiveRoots z i^N))

theorem nonzeroIndices_mem {m : ℕ} (z : Fin m → ℂ) (i : Fin m) :
    i ∈ nonzeroIndices z ↔ z i ≠ 0 := by classical simp [nonzeroIndices]

theorem zeroIndices_mem {m : ℕ} (z : Fin m → ℂ) (i : Fin m) :
    i ∈ zeroIndices z ↔ z i = 0 := by
  classical
  simp [zeroIndices,nonzeroIndices]

theorem positiveRoots_ne_zero {m : ℕ} (z : Fin m → ℂ) (i : Fin (nonzeroIndices z).card) :
    positiveRoots z i ≠ 0 :=
  (nonzeroIndices_mem z _).mp (Finset.orderEmbOfFin_mem _ rfl i)

theorem nonzeroFactor_eq_filter {m : ℕ} (z : Fin m → ℂ) :
    nonzeroFactor z = ∏ i ∈ nonzeroIndices z, (Polynomial.X-Polynomial.C (z i)) := by
  classical
  conv_rhs => rw [←Finset.map_orderEmbOfFin_univ (nonzeroIndices z) rfl,Finset.prod_map]
  rfl

theorem powerFactor_eq_filter {m : ℕ} (z : Fin m → ℂ) (N : ℕ) :
    powerFactor z N = ∏ i ∈ nonzeroIndices z, (Polynomial.X-Polynomial.C (z i^N)) := by
  classical
  conv_rhs => rw [←Finset.map_orderEmbOfFin_univ (nonzeroIndices z) rfl,Finset.prod_map]
  rfl

theorem nonzeroFactor_monic {m : ℕ} (z : Fin m → ℂ) : (nonzeroFactor z).Monic := by
  exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)

theorem powerFactor_monic {m : ℕ} (z : Fin m → ℂ) (N : ℕ) : (powerFactor z N).Monic := by
  exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)

theorem nonzeroFactor_constant_ne_zero {m : ℕ} (z : Fin m → ℂ) : (nonzeroFactor z).coeff 0 ≠ 0 := by
  have hEval : (nonzeroFactor z).eval 0 = ∏ i, -positiveRoots z i := by
    simp [nonzeroFactor,Polynomial.eval_prod]
  rw [Polynomial.coeff_zero_eq_eval_zero,hEval]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (positiveRoots_ne_zero z i))

theorem powerFactor_constant_ne_zero {m : ℕ} (z : Fin m → ℂ) (N : ℕ) : (powerFactor z N).coeff 0 ≠ 0 := by
  have hEval : (powerFactor z N).eval 0 = ∏ i, -(positiveRoots z i^N) := by
    simp [powerFactor,Polynomial.eval_prod]
  rw [Polynomial.coeff_zero_eq_eval_zero,hEval]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (pow_ne_zero N (positiveRoots_ne_zero z i)))

theorem factorization {m : ℕ} (z : Fin m → ℂ) :
    (∏ i, (Polynomial.X-Polynomial.C (z i))) = Polynomial.X^(zeroCount z)*nonzeroFactor z := by
  classical
  have hZero : (∏ i ∈ zeroIndices z, (Polynomial.X-Polynomial.C (z i))) = Polynomial.X^(zeroCount z) := by
    calc
      _ = ∏ _i ∈ zeroIndices z, (Polynomial.X : ℂ[X]) := Finset.prod_congr rfl (by
        intro i hi;rw [(zeroIndices_mem z i).mp hi];simp)
      _ = _ := by simp [zeroCount]
  have h := Finset.prod_compl_mul_prod (nonzeroIndices z) (fun i => Polynomial.X-Polynomial.C (z i))
  change (∏ i ∈ zeroIndices z, (Polynomial.X-Polynomial.C (z i)))*
    (∏ i ∈ nonzeroIndices z, (Polynomial.X-Polynomial.C (z i))) = _ at h
  rw [hZero,←nonzeroFactor_eq_filter] at h
  exact h.symm

theorem powered_factorization {m : ℕ} (z : Fin m → ℂ) (N : ℕ) (hN : 0 < N) :
    (∏ i, (Polynomial.X-Polynomial.C (z i^N))) = Polynomial.X^(zeroCount z)*powerFactor z N := by
  classical
  have hZero : (∏ i ∈ zeroIndices z, (Polynomial.X-Polynomial.C (z i^N))) = Polynomial.X^(zeroCount z) := by
    calc
      _ = ∏ _i ∈ zeroIndices z, (Polynomial.X : ℂ[X]) := Finset.prod_congr rfl (by
        intro i hi;rw [(zeroIndices_mem z i).mp hi];simp [ne_of_gt hN])
      _ = _ := by simp [zeroCount]
  have h := Finset.prod_compl_mul_prod (nonzeroIndices z) (fun i => Polynomial.X-Polynomial.C (z i^N))
  change (∏ i ∈ zeroIndices z, (Polynomial.X-Polynomial.C (z i^N)))*
    (∏ i ∈ nonzeroIndices z, (Polynomial.X-Polynomial.C (z i^N))) = _ at h
  rw [hZero,←powerFactor_eq_filter] at h
  exact h.symm

theorem nonzeroFactor_natDegree {m : ℕ} (z : Fin m → ℂ) :
    (nonzeroFactor z).natDegree = (nonzeroIndices z).card :=
  NLAGraeffeRootSquaring.product_natDegree _

theorem powerFactor_natDegree {m : ℕ} (z : Fin m → ℂ) (N : ℕ) :
    (powerFactor z N).natDegree = (nonzeroIndices z).card :=
  NLAGraeffeRootSquaring.product_natDegree _

theorem count_balance {m : ℕ} (z : Fin m → ℂ) : zeroCount z+(nonzeroIndices z).card = m := by
  have h := congrArg Polynomial.natDegree (factorization z)
  rw [NLAGraeffeRootSquaring.product_natDegree,
    Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) (nonzeroFactor_monic z).ne_zero,
    Polynomial.natDegree_X_pow,nonzeroFactor_natDegree] at h
  exact h.symm

theorem zeroCount_le {m : ℕ} (z : Fin m → ℂ) : zeroCount z ≤ m := by
  have h := count_balance z;omega

theorem nonzero_count_le {m : ℕ} (z : Fin m → ℂ) : (nonzeroIndices z).card ≤ m := by
  have h := count_balance z;omega

theorem positiveRoots_norm_monotone {m : ℕ} (z : Fin m → ℂ) (hOrder : Monotone (fun i => ‖z i‖)) :
    Monotone (fun i => ‖positiveRoots z i‖) := by
  intro i j hij
  exact hOrder (((nonzeroIndices z).orderEmbOfFin rfl).monotone hij)

theorem positiveRoots_log_monotone {m : ℕ} (z : Fin m → ℂ) (hOrder : Monotone (fun i => ‖z i‖)) :
    Monotone (fun i => Real.log ‖positiveRoots z i‖) := by
  intro i j hij
  exact Real.log_le_log (norm_pos_iff.mpr (positiveRoots_ne_zero z i)) (positiveRoots_norm_monotone z hOrder hij)

theorem trailing_degree {m : ℕ} (z : Fin m → ℂ) :
    (∏ i, (Polynomial.X-Polynomial.C (z i))).natTrailingDegree = zeroCount z := by
  rw [factorization,mul_comm,Polynomial.natTrailingDegree_mul_X_pow (nonzeroFactor_monic z).ne_zero]
  have h : (nonzeroFactor z).natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (nonzeroFactor_constant_ne_zero z))
  rw [h,Nat.zero_add]

theorem powered_trailing_degree {m : ℕ} (z : Fin m → ℂ) (N : ℕ) (hN : 0 < N) :
    (∏ i, (Polynomial.X-Polynomial.C (z i^N))).natTrailingDegree = zeroCount z := by
  rw [powered_factorization z N hN,mul_comm,Polynomial.natTrailingDegree_mul_X_pow (powerFactor_monic z N).ne_zero]
  have h : (powerFactor z N).natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (powerFactor_constant_ne_zero z N))
  rw [h,Nat.zero_add]

end NLARootZeroSplit
end
