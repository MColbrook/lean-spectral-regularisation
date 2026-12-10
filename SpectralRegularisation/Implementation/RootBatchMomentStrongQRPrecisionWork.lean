module

public import SpectralRegularisation.Implementation.RootBatchQROperatorLowerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator BigOperators

theorem uniform_entry_operator_bound {n : ℕ} (n1 : 1≤n)
    (G : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) (ε0 : 0≤ε)
    (entries : ∀ i j,‖G i j‖≤ε/(n:ℝ)) : ‖G‖≤ε := by
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have frob : frobeniusSquared G≤ε^2 := by
    unfold frobeniusSquared
    calc
      _ ≤ ∑ _ : Fin n,∑ _ : Fin n,(ε/(n:ℝ))^2 :=
        Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>pow_le_pow_left₀ (norm_nonneg _) (entries i j) 2))
      _ = ε^2 := by simp;field_simp
  have square := (operatorNorm_square_le_frobeniusSquared G).trans frob
  nlinarith [norm_nonneg G]

/-- The manuscript's actual twenty-logarithm floor gives a stronger bound
than the coarse quarter-isometry estimate used only for earlier panels. -/
theorem strong_qr_entry_precision (n b : ℕ) (n1 : 1≤n)
    (floor : 20*Nat.clog 2 (2*n)≤b) :
    1/(groupScale b)^2≤1/(1000000*(n:ℝ)) := by
  let c := Nat.clog 2 (2*n)
  have base : 2*n≤2^c := Nat.le_pow_clog (by decide) _
  have c1 : 1≤c := by
    by_contra h
    have c0 : c=0 := by omega
    rw [c0] at base
    norm_num at base
    omega
  have nc : n≤2^c := (show n≤2*n by omega).trans base
  have cap : 1000000*n≤(2^b)^2 := by
    calc
      _ ≤ 2^20*2^c := Nat.mul_le_mul (by norm_num) nc
      _ = 2^(20+c) := by rw [pow_add]
      _ ≤ 2^(2*b) := Nat.pow_le_pow_right (by decide) (by change 20*c≤b at floor;omega)
      _ = (2^b)^2 := by rw [←pow_mul];congr 1;omega
  have realCap : 1000000*(n:ℝ)≤(groupScale b)^2 := by unfold groupScale;exact_mod_cast cap
  exact one_div_le_one_div_of_le (by positivity) realCap

theorem strong_qr_gram_bound {n : ℕ} (n1 : 1≤n)
    (Q : Matrix (Fin n) (Fin n) ℂ) (b : Fin n→ℕ)
    (floor : ∀ j,20*Nat.clog 2 (2*n)≤b j)
    (upper : ∀ i j,i≤j → ‖(Qᴴ*Q-1) i j‖≤1/(groupScale (b j))^2) :
    ‖Qᴴ*Q-1‖≤1/1000000 := by
  apply uniform_entry_operator_bound n1 _ (1/1000000) (by norm_num)
  intro i j
  have bound : ‖(Qᴴ*Q-1) i j‖≤1/(1000000*(n:ℝ)) := by
    rcases le_total i j with ij|ji
    · exact (upper i j ij).trans (strong_qr_entry_precision n (b j) n1 (floor j))
    · have sym : (Qᴴ*Q-1).IsHermitian := (Matrix.isHermitian_conjTranspose_mul_self Q).sub Matrix.isHermitian_one
      rw [←sym.apply i j,norm_star]
      exact (upper j i ji).trans (strong_qr_entry_precision n (b i) n1 (floor i))
  simpa only [div_div] using bound

end NLARootBatch.MomentConstruction
end
