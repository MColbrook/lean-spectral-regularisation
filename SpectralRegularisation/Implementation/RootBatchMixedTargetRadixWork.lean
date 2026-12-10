module

public import SpectralRegularisation.Implementation.RootBatchMixedTargetMeshErrorWork

@[expose] public section

/-! A fixed linear number of precision bits suffices for the mantissas
and every radix digit of a normalized selected-target group. -/
namespace NLARootBatch.Packed

theorem dyadic_target_choices (n b : ℕ) (n1 : 1≤n) (budget : (2*n)^4≤2^b) :
    let T:=(2:ℕ)^b
    let H:=(2:ℕ)^(12*b)
    let bits:=26*b
    1≤H ∧ 2*H<2^bits ∧ (4*n:ℤ)*(H:ℤ)^2<(2^bits:ℕ) ∧
      16*(n:ℝ)*(T:ℝ)≤(H:ℝ)*((T:ℝ)⁻¹)^8 ∧ 1≤(H:ℝ)*((T:ℝ)⁻¹)^8 := by
  intro T H bits
  have hh : H=T^12:=by dsimp only [H,T];rw [←pow_mul];congr 1;omega
  have bb : (2:ℕ)^bits=T^26:=by dsimp only [bits,T];rw [←pow_mul];congr 1;omega
  have nf : n≤n^4:=by simpa using Nat.pow_le_pow_right (by omega : 0<n) (by decide : 1≤4)
  have nt : 16*n≤T:=by dsimp only [T]; nlinarith only [budget,nf]
  have tp : 1≤T:=by omega
  have high : 2<T:=by omega
  have large : 4*n<T^2:=by nlinarith only [nt,Nat.mul_le_mul_right T tp,n1]
  have t24 : (T^12)^2=T^24:=by ring
  have digit : 4*n*H^2<2^bits:=by
    rw [hh,bb,t24,show T^26=T^2*T^24 by ring]
    exact Nat.mul_lt_mul_of_pos_right large (by positivity)
  have shift : 2*H<2^bits:=by
    rw [hh,bb,show T^26=T^14*T^12 by ring]
    have gt : 2<T^14:=lt_of_lt_of_le high (by simpa using Nat.pow_le_pow_right (by omega : 0<T) (by decide : 1≤14))
    exact Nat.mul_lt_mul_of_pos_right gt (by positivity)
  have rp : 0<(T:ℝ):=by exact_mod_cast (show 0<T by omega)
  have tr : 1≤(T:ℝ):=by exact_mod_cast tp
  have rt : (16:ℝ)*n≤T:=by exact_mod_cast nt
  have t3 : (T:ℝ)≤(T:ℝ)^3:=by simpa using pow_le_pow_right₀ tr (by decide : 1≤3)
  have hy : (H:ℝ)*(T:ℝ)⁻¹^8=(T:ℝ)^4:=by rw [hh,Nat.cast_pow];field_simp
  have size : 16*(n:ℝ)*(T:ℝ)≤(T:ℝ)^4:=by
    calc
      _ ≤ (T:ℝ)^3*T:=mul_le_mul_of_nonneg_right (rt.trans t3) rp.le
      _ = _:=by ring
  refine ⟨by rw [hh];exact Nat.one_le_pow _ _ (by omega),shift,by exact_mod_cast digit,by rwa [hy],?_⟩
  rw [hy];exact one_le_pow₀ tr

end NLARootBatch.Packed
