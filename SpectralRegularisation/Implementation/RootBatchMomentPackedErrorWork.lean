module

public import SpectralRegularisation.Implementation.RootBatchMomentEntryRoundingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentConstruction
open scoped BigOperators
/-- Include the physical packed block and factor eight. Rows outside the
other feature's support need no computed product; one extra bit gives slack. -/
theorem packed_moment_error {d : ℕ}
    (u v uq vq x : Fin d→ℂ) (G Gq : Fin d→Fin d→ℂ) (δ ε : ℝ)
    (δ0 : 0≤δ) (δ1 : δ≤1) (half : δ≤ε/2)
    (hu : ∀ i,‖u i‖≤2) (hv : ∀ i,‖v i‖≤2) (hg : ∀ i j,‖G i j‖≤16)
    (eu : ∀ i,‖uq i-u i‖≤δ) (ev : ∀ i,‖vq i-v i‖≤δ)
    (eg : ∀ i j,‖Gq i j-G i j‖≤δ)
    (product : ∀ i,uq i=0 ∨ ‖x i-(∑ j,Gq i j*vq j)/8‖≤δ) :
    ‖(8:ℂ)*(∑ i,star (uq i)*x i)-(∑ i,∑ j,star (u i)*G i j*v j)‖≤128*(d:ℝ)^2*ε := by
  by_cases empty : d=0
  · subst d; simp
  have d1 : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have uqBound (i : Fin d) : ‖uq i‖≤3 := by
    have triangle := norm_add_le (uq i-u i) (u i)
    rw [sub_add_cancel] at triangle
    linarith [eu i,hu i]
  have term (i : Fin d) :
      ‖(8:ℂ)*star (uq i)*x i-star (uq i)*(∑ j,Gq i j*vq j)‖≤24*δ := by
    rcases product i with zero|error
    · simp [zero]; positivity
    · have identity : (8:ℂ)*star (uq i)*x i-star (uq i)*(∑ j,Gq i j*vq j)=
          (8:ℂ)*star (uq i)*(x i-(∑ j,Gq i j*vq j)/8) := by ring
      calc
        _ = 8*‖uq i‖*‖x i-(∑ j,Gq i j*vq j)/8‖ := by rw [identity]; simp [norm_mul]
        _ ≤ 8*3*δ := by gcongr; exact uqBound i
        _ = 24*δ := by ring
  let B := ∑ i,∑ j,star (uq i)*Gq i j*vq j
  let E := (8:ℂ)*(∑ i,star (uq i)*x i)
  let A := ∑ i,∑ j,star (u i)*G i j*v j
  have expand : E-B=∑ i,((8:ℂ)*star (uq i)*x i-star (uq i)*(∑ j,Gq i j*vq j)) := by
    simp only [E,B,Finset.mul_sum,Finset.sum_sub_distrib,mul_assoc]
  have computed : ‖E-B‖≤24*(d:ℝ)*δ := by
    rw [expand]
    calc
      _ ≤ ∑ i,‖(8:ℂ)*star (uq i)*x i-star (uq i)*(∑ j,Gq i j*vq j)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin d,24*δ := Finset.sum_le_sum (fun i _=>term i)
      _ = 24*(d:ℝ)*δ := by simp;ring
  have rounded : ‖B-A‖≤128*(d:ℝ)^2*δ :=
    finite_moment_rounding_error u v uq vq G Gq δ δ0 δ1 hu hv hg eu ev eg
  have square : (d:ℝ)≤(d:ℝ)^2 := by nlinarith
  have coefficient : 24*(d:ℝ)+128*(d:ℝ)^2≤256*(d:ℝ)^2 := by linarith
  change ‖E-A‖≤_
  calc
    _ = ‖(E-B)+(B-A)‖ := by congr 1;ring
    _ ≤ ‖E-B‖+‖B-A‖ := norm_add_le _ _
    _ ≤ 24*(d:ℝ)*δ+128*(d:ℝ)^2*δ := add_le_add computed rounded
    _ = (24*(d:ℝ)+128*(d:ℝ)^2)*δ := by ring
    _ ≤ 256*(d:ℝ)^2*δ := mul_le_mul_of_nonneg_right coefficient δ0
    _ ≤ 256*(d:ℝ)^2*(ε/2) := mul_le_mul_of_nonneg_left half (by positivity)
    _ = 128*(d:ℝ)^2*ε := by ring
end NLARootBatch.MomentConstruction
end
