module

public import SpectralRegularisation.Implementation.RootBatchFinalBasisL2Work

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open scoped BigOperators

theorem column_term_precision {N b : ℕ} (n2 : 2≤N) (budget : (2*N)^4≤2^b) :
    2/(groupScale b)^7≤1/(20000*(N:ℝ)^5) :=by
  have nr : (2:ℝ)≤N:=by exact_mod_cast n2
  have np : (0:ℝ)<N:=by linarith
  have s : (0:ℝ)<groupScale b:=by unfold groupScale;positivity
  have first : ((2:ℝ)*N)^4≤groupScale b:=by
    unfold groupScale;exact_mod_cast budget
  have powers:=pow_le_pow_left₀ (by positivity : (0:ℝ)≤(2*N)^4) first 7
  have large : (40000:ℝ)*(N:ℝ)^5≤((2:ℝ)*N)^28:=by
    rw [mul_pow]
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ (by linarith) (by decide : 5≤28)) (by positivity) (by norm_num)
  have up : (40000:ℝ)*(N:ℝ)^5≤(groupScale b)^7:=large.trans (by simpa only [←pow_mul] using powers)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [up]

/-- The paper's columnwise QR error and normalized-coordinate bounds imply
the actual reference error used by the final Euclidean conversion. -/
theorem reconstruction_from_column_errors {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N : ℕ} (n2 : 2≤N) (b : Fin N→ℕ) (old new : Fin N→E) (y : Fin N→ℂ)
    (budget : ∀ i,(2*N)^4≤2^(b i)) (amp : ∀ i,‖y i‖≤2*groupScale (b i))
    (reconstruct : ∀ i,‖new i-old i‖≤1/(groupScale (b i))^8) :
    ‖(∑ i,y i • new i)-(∑ i,y i • old i)‖≤1/(20000*(N:ℝ)^4) :=by
  have np : (0:ℝ)<N:=by exact_mod_cast (show 0<N by omega)
  have term (i : Fin N) : ‖y i • new i-y i • old i‖≤1/(20000*(N:ℝ)^5):=by
    rw [←smul_sub,norm_smul]
    have s : (0:ℝ)<groupScale (b i):=by unfold groupScale;positivity
    calc
      _ ≤ (2*groupScale (b i))*(1/(groupScale (b i))^8):=
        mul_le_mul (amp i) (reconstruct i) (norm_nonneg _) (by positivity)
      _ = 2/(groupScale (b i))^7:=by field_simp
      _ ≤ _:=column_term_precision n2 (budget i)
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin N,‖y i • new i-y i • old i‖:=norm_sum_le _ _
    _ ≤ ∑ _ : Fin N,1/(20000*(N:ℝ)^5):=Finset.sum_le_sum (fun i _=>term i)
    _ = (N:ℝ)*(1/(20000*(N:ℝ)^5)):=by simp
    _ = _:=by field_simp
end NLARootBatch.Packed
end
