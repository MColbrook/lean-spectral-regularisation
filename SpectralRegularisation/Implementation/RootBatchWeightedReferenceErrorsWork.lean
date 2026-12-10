module

public import SpectralRegularisation.Implementation.RootBatchPhysicalOverlapPerturbationWork

@[expose] public section

/-! Aggregate the nonuniform reference-coordinate errors using the
individual column and dual-row norms, retaining the compensating
factor in the quantization mesh. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

theorem weighted_coordinate_error {n : ℕ} (y : Fin n→EuclideanSpace ℂ (Fin n))
    (d : Fin n→ℂ) (A B : Fin n→ℝ) (C : ℝ)
    (dy : ∀ i,‖d i‖≤A i) (yn : ∀ i,‖y i‖≤B i) (prod : ∀ i,A i*B i≤C) :
    ‖∑ i,d i • y i‖≤n*C := by
  calc
    _ ≤ ∑ i,‖d i • y i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n,C := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact (mul_le_mul (dy i) (yn i) (norm_nonneg _) ((norm_nonneg _).trans (dy i))).trans (prod i)
    _ = _ := by simp

theorem sign_reference_error {n : ℕ} (cols dualRows : Fin n→EuclideanSpace ℂ (Fin n))
    (da db : Fin n→ℂ) (b : Fin n→ℕ) (e ε : ℝ) (ep : 0≤e)
    (mesh : 4*(n:ℝ)^2*e≤ε)
    (ac : ∀ i,‖da i‖≤2*n*e) (bc : ∀ i,‖db i‖≤2*n*e/(2:ℝ)^(b i))
    (cc : ∀ i,‖cols i‖≤2) (rc : ∀ i,‖dualRows i‖≤(2:ℝ)^(b i)) :
    ‖∑ i,da i • cols i‖≤ε ∧ ‖∑ i,db i • dualRows i‖≤ε := by
  constructor
  · have h:=weighted_coordinate_error cols da (fun _=>2*n*e) (fun _=>2) (4*n*e)
      ac cc (fun _=>by ring_nf;exact le_rfl)
    calc
      _ ≤ _ := h
      _ = 4*(n:ℝ)^2*e := by ring
      _ ≤ _ := mesh
  · have h:=weighted_coordinate_error dualRows db (fun i=>2*n*e/(2:ℝ)^(b i)) (fun i=>(2:ℝ)^(b i))
      (2*n*e) bc rc (fun i=>by rw [div_mul_cancel₀ _ (by positivity : (2:ℝ)^(b i)≠0)])
    calc
      _ ≤ _ := h
      _ ≤ 4*(n:ℝ)^2*e := by nlinarith only [mul_nonneg (sq_nonneg (n:ℝ)) ep]
      _ ≤ _ := mesh

end NLARootBatch.Gather
end
