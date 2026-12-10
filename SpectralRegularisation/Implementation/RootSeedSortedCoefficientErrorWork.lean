module

public import SpectralRegularisation.Implementation.RootSeedRootPerturbationL1Work
public import SpectralRegularisation.Implementation.RootFactorErrorMergeWork
public import SpectralRegularisation.Implementation.ComplexSortShiftAllocatedGeometryWork

@[expose] public section

/-! Coefficient error of the actual allocated sort-and-shift result.
Finite product views reuse pinned Mathlib; the L1 telescoping estimate and
actual permutation/displacement/norm results are reused with attribution.
The target error is derived here, rather than supplied to the row updater. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedSortedCoefficientError
open Polynomial DeterministicSpectralRegularisation NLARootResidualCover
  NLARootSeedPolynomialPerturbation NLARootSeedRootPerturbationL1
  NLAComplexSelectionMemory
open scoped BigOperators

theorem linearProduct_finRange {n : ℕ} (nodes : Fin n → ℂ) :
    linearProduct ((List.finRange n).map nodes)=∏ i,(X-C (nodes i)) := by
  simp only [linearProduct,List.map_map,Function.comp_def]
  exact (Fin.prod_univ_def _).symm

theorem finite_product_error {n : ℕ} (a b : Fin n → ℂ) (e : ℝ) (he : 0 ≤ e)
    (ha : ∀ i,‖a i‖ ≤ 3) (hb : ∀ i,‖b i‖ ≤ 3) (hd : ∀ i,‖a i-b i‖ ≤ e) :
    coefficientNorm ((∏ i,(X-C (a i)))-(∏ i,(X-C (b i)))) ≤ (n:ℝ)*e*(4:ℝ)^n := by
  let pairs := (List.finRange n).map (fun i=>(a i,b i))
  have hn : ∀ p ∈ pairs,‖p.1‖ ≤ 3 ∧ ‖p.2‖ ≤ 3 := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact ⟨ha i,hb i⟩
  have hdelta : ∀ p ∈ pairs,‖p.1-p.2‖ ≤ e := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact hd i
  have h := paired_product_coefficientNorm_bound pairs e he hn hdelta
  simpa only [pairs,List.map_map,Function.comp_def,List.length_map,List.length_finRange,
    linearProduct_finRange] using h

theorem allocated_shift_error {initial final : MachineState}
    (h : NLAComplexSortShiftAllocated.Result initial final) (hs : 0 ≤ initial.registers 190)
    (hR : ∀ j : Fin (initial.indices 0),‖word initial.memory (initial.indices 91051) j‖ ≤ 5/2)
    (hsmall : (initial.indices 0:ℝ)*initial.registers 190 ≤ 1/2) :
    coefficientNorm
      ((∏ j : Fin (initial.indices 0),(X-C (word initial.memory (initial.indices 91051) j)))-
       (∏ j : Fin (initial.indices 0),(X-C (word final.memory (final.indices 91051) j)))) ≤
      (initial.indices 0:ℝ)^2*initial.registers 190*(4:ℝ)^(initial.indices 0) := by
  rw [←h.factor_product_unchanged]
  have hsorted := h.sorted_norm_bound (5/2) hR
  have hd (j : Fin (initial.indices 0)) :
      ‖word final.memory (initial.indices 31) j-word final.memory (final.indices 91051) j‖ ≤
        (initial.indices 0:ℝ)*initial.registers 190 := by
    rw [h.nodes,norm_sub_rev,h.displacement hs j]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_lt j.isLt)) hs
  have he := finite_product_error
    (fun j : Fin (initial.indices 0)=>word final.memory (initial.indices 31) j)
    (fun j : Fin (initial.indices 0)=>word final.memory (final.indices 91051) j)
    ((initial.indices 0:ℝ)*initial.registers 190) (mul_nonneg (Nat.cast_nonneg _) hs)
    (by intro i; linarith [hsorted i]) (h.actual_nodes_norm hs hR hsmall) hd
  convert he using 1 <;> ring

theorem allocated_total_error {initial final : MachineState}
    (h : NLAComplexSortShiftAllocated.Result initial final) (hs : 0 ≤ initial.registers 190)
    (hR : ∀ j : Fin (initial.indices 0),‖word initial.memory (initial.indices 91051) j‖ ≤ 5/2)
    (hsmall : (initial.indices 0:ℝ)*initial.registers 190 ≤ 1/2) (p : ℂ[X]) (error : ℝ)
    (hp : coefficientNorm (p-(∏ j : Fin (initial.indices 0),
      (X-C (word initial.memory (initial.indices 91051) j)))) ≤ error) :
    coefficientNorm (p-(∏ j : Fin (initial.indices 0),
      (X-C (word final.memory (final.indices 91051) j)))) ≤
        error+(initial.indices 0:ℝ)^2*initial.registers 190*(4:ℝ)^(initial.indices 0) := by
  have hshift := allocated_shift_error h hs hR hsmall
  rw [NLARootFactorErrorMerge.coefficientNorm_eq] at hp hshift ⊢
  have hid : p-(∏ j : Fin (initial.indices 0),(X-C (word final.memory (final.indices 91051) j)))=
      (p-(∏ j : Fin (initial.indices 0),(X-C (word initial.memory (initial.indices 91051) j))))+
      ((∏ j : Fin (initial.indices 0),(X-C (word initial.memory (initial.indices 91051) j)))-
        (∏ j : Fin (initial.indices 0),(X-C (word final.memory (final.indices 91051) j)))) := by ring
  rw [hid]
  exact (NLAPolynomialCoefficientL1.coeffNorm_add_le _ _).trans (add_le_add hp hshift)

end NLARootSeedSortedCoefficientError
end
