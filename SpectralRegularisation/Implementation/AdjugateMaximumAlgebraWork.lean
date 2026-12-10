module

public import SpectralRegularisation.Implementation.AdjugateMinorAlgebraWork

@[expose] public section

namespace NLAAdjugateMaximumAlgebra
open NLAAdjugateMinorAlgebra

theorem flattened_indices (k q : ℕ) (hk : 0<k) (hq : q<k*k) :
 q/k<k ∧ q%k<k ∧ (q/k)*k+q%k=q := by
 refine ⟨?_,Nat.mod_lt _ hk,?_⟩
 · by_contra h
   have hle : k ≤ q/k := by omega
   have hm:=Nat.mul_le_mul_right k hle
   have hd:=Nat.div_mul_le_self q k
   nlinarith
 · simpa only [Nat.mul_comm] using Nat.div_add_mod q k

theorem matrix_index_lt (k : ℕ) (i j : Fin k) : i.val*k+j.val<k*k := by
 have hm:=Nat.mul_le_mul_right k (show i.val+1 ≤ k by omega)
 nlinarith [j.isLt]

theorem normSq_mono {z w : ℂ} (h : ‖z‖ ≤ ‖w‖) : Complex.normSq z ≤ Complex.normSq w := by
 rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
 have hp:=mul_nonneg (sub_nonneg.mpr h) (add_nonneg (norm_nonneg w) (norm_nonneg z))
 nlinarith

theorem selected_matrix_entry (k q output : ℕ) (memory : ℕ → ℝ)
 (M : Matrix (Fin k) (Fin k) ℂ) (hk : 0<k) (hq : q<k*k)
 (hw : ∀ i j : Fin k,readComplex memory output (i.val*k+j.val)=M i j)
 (hMax : ∀ p<k*k,‖readComplex memory output p‖ ≤ ‖readComplex memory output q‖) :
 let row : Fin k:=⟨q/k,(flattened_indices k q hk hq).1⟩
 let col : Fin k:=⟨q%k,(flattened_indices k q hk hq).2.1⟩
 readComplex memory output q=M row col ∧
 (∀ i j : Fin k,‖M i j‖ ≤ ‖M row col‖) ∧
 (∀ i j : Fin k,Complex.normSq (M i j) ≤ Complex.normSq (M row col)) := by
 dsimp only
 have hqword:=hw ⟨q/k,(flattened_indices k q hk hq).1⟩ ⟨q%k,(flattened_indices k q hk hq).2.1⟩
 simp only [Fin.val_mk,(flattened_indices k q hk hq).2.2] at hqword
 have hn : ∀ i j : Fin k,‖M i j‖ ≤
  ‖M ⟨q/k,(flattened_indices k q hk hq).1⟩ ⟨q%k,(flattened_indices k q hk hq).2.1⟩‖ := by
  intro i j
  have h:=hMax (i.val*k+j.val) (matrix_index_lt k i j)
  simpa only [hw i j,hqword] using h
 exact ⟨hqword,hn,fun i j=>normSq_mono (hn i j)⟩

end NLAAdjugateMaximumAlgebra
