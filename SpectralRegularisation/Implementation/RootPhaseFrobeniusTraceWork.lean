module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialDataWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootLocalStagePotential
open Matrix DeterministicSpectralRegularisation
open scoped BigOperators Matrix.Norms.L2Operator

/-- Hilbert–Schmidt Cauchy–Schwarz applied to the Frobenius pairing.
The finite scalar inequality is mathlib's Real.sum_mul_le_sqrt_mul_sqrt. -/
theorem trace_le_frobenius_product {n : ℕ} (X Y : CMatrix n) :
    ‖Matrix.trace (Xᴴ*Y)‖ ≤ frob X*frob Y := by
  have cs:=Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun ij : Fin n × Fin n=>‖X ij.1 ij.2‖) (fun ij=>‖Y ij.1 ij.2‖)
  simp only [Fintype.sum_prod_type] at cs
  calc
    ‖Matrix.trace (Xᴴ*Y)‖ ≤ ∑ j : Fin n,‖(Xᴴ*Y) j j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin n,∑ i : Fin n,‖X i j‖*‖Y i j‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [Matrix.mul_apply]
      simpa only [norm_mul,Matrix.conjTranspose_apply,norm_star] using
        norm_sum_le Finset.univ (fun i=>(Xᴴ) j i * Y i j)
    _ = ∑ i : Fin n,∑ j : Fin n,‖X i j‖*‖Y i j‖ := Finset.sum_comm
    _ ≤ frob X*frob Y := cs

end NLARootLocalStagePotential
end
