module

public import SpectralRegularisation.Implementation.BalancedRecoveryClockGeometryWork
public import SpectralRegularisation.Implementation.BrentKungModularProductRuntimeWork
public import SpectralRegularisation.Implementation.BrentKungRawLaurentRowRuntimeWork
public import SpectralRegularisation.Implementation.PolynomialExpRuntimeWork
public import SpectralRegularisation.Implementation.ToomBackendRuntimeWork

@[expose] public section

/-! Fixed radix four, power two. Every scalar below is chosen before runtime
size or precision. These bounds use the already executed public leaf clocks. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryClockLeaves
open NLABalancedRecoveryClockGeometry

def baseConstant : ℝ := 1+
  |((NLAToomProductBackend.rootConstant 4*16:ℕ):ℝ)|+
  |NLAPolynomialFullGcdOuterRate.monicClockConstant 2|+
  |NLABrentKungModularProductRuntime.clockConstant 2|+
  |NLABrentKungRawLaurentRowRuntime.clockConstant 2|+
  |NLAPolynomialExpRuntime.clockConstant 2|

theorem base_bounds : 1 ≤ baseConstant ∧
    ((NLAToomProductBackend.rootConstant 4*16:ℕ):ℝ) ≤ baseConstant ∧
    NLAPolynomialFullGcdOuterRate.monicClockConstant 2 ≤ baseConstant ∧
    NLABrentKungModularProductRuntime.clockConstant 2 ≤ baseConstant ∧
    NLABrentKungRawLaurentRowRuntime.clockConstant 2 ≤ baseConstant ∧
    NLAPolynomialExpRuntime.clockConstant 2 ≤ baseConstant := by
  unfold baseConstant
  have h1:=abs_nonneg (((NLAToomProductBackend.rootConstant 4*16:ℕ):ℝ))
  have h2:=abs_nonneg (NLAPolynomialFullGcdOuterRate.monicClockConstant 2)
  have h3:=abs_nonneg (NLABrentKungModularProductRuntime.clockConstant 2)
  have h4:=abs_nonneg (NLABrentKungRawLaurentRowRuntime.clockConstant 2)
  have h5:=abs_nonneg (NLAPolynomialExpRuntime.clockConstant 2)
  have g1:=le_abs_self (((NLAToomProductBackend.rootConstant 4*16:ℕ):ℝ))
  have g2:=le_abs_self (NLAPolynomialFullGcdOuterRate.monicClockConstant 2)
  have g3:=le_abs_self (NLABrentKungModularProductRuntime.clockConstant 2)
  have g4:=le_abs_self (NLABrentKungRawLaurentRowRuntime.clockConstant 2)
  have g5:=le_abs_self (NLAPolynomialExpRuntime.clockConstant 2)
  split_ands <;> linarith

theorem size_bounds (m b : ℕ) (hm : 1 ≤ m) :
    1 ≤ (logSize m b:ℝ) ∧ 1 ≤ mass m ∧ (m:ℝ) ≤ mass m := by
  have hl : 1 ≤ logSize m b := by unfold logSize;omega
  have hr:=natural_le_mass m hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact ⟨by exact_mod_cast hl,by linarith,hr⟩

theorem log_bound (m b n : ℕ) (hn : n ≤ 16*inputSize m b) :
    (Nat.clog 2 n:ℝ)+2 ≤ 6*(logSize m b:ℝ) := by
  have h:=clog_scaled_bound m b n hn
  have h' : (Nat.clog 2 n:ℝ) ≤ 4+(Nat.clog 2 (inputSize m b):ℝ) := by exact_mod_cast h
  have hcast : (logSize m b:ℝ)=(Nat.clog 2 (inputSize m b):ℝ)+1 := by
    simp only [logSize,Nat.cast_add,Nat.cast_one]
  have hz : (0:ℝ) ≤ Nat.clog 2 (inputSize m b) := by positivity
  linarith

theorem toom_bound (m n : ℕ) (hnpos : 0<n) (hn : n ≤ 10*m) :
    (NLAToomRootExecution.rootClock 4 n:ℝ) ≤ 100*baseConstant*mass m := by
  have h:=NLAToomBackendRuntime.rootClock_le_real_power 2 n (by decide) hnpos
  have he : (1+(2:ℝ)⁻¹)=(3/2:ℝ) := by norm_num
  have hs:=scaled_rpow_bound 10 m n (by decide) hn
  norm_num only [Nat.cast_ofNat] at hs
  have hb:=base_bounds.2.1
  have hnon : 0 ≤ baseConstant := by linarith [base_bounds.1]
  calc
    _ ≤ ((NLAToomProductBackend.rootConstant 4*16:ℕ):ℝ)*(n:ℝ)^(3/2:ℝ) := by
      simpa only [show 2^2=4 from rfl,show (4:ℕ)^2=16 from rfl,Nat.cast_ofNat,he] using h
    _ ≤ baseConstant*(100*mass m) := mul_le_mul hb hs (by positivity) hnon
    _=100*baseConstant*mass m := by ring

theorem product_bound (m b : ℕ) (hm : 2 ≤ m) :
    (NLABrentKungModularProductProgram.productClock 4 m:ℝ) ≤
      6*baseConstant*(logSize m b:ℝ)*mass m := by
  have h:=NLABrentKungModularProductRuntime.productClock_bound 2 m (by decide) (by omega)
  have he : NLAPolynomialClientRuntime.exponent 2=(3/2:ℝ) := by norm_num [NLAPolynomialClientRuntime.exponent]
  have hl:=log_bound m b m (by unfold inputSize;omega)
  have hb:=base_bounds.2.2.2.1
  have hnon : 0 ≤ baseConstant := by linarith [base_bounds.1]
  calc
    _ ≤ NLABrentKungModularProductRuntime.clockConstant 2*((Nat.clog 2 m:ℝ)+2)*mass m := by
      simpa only [show 2^2=4 from rfl,he,mass] using h
    _ ≤ baseConstant*(6*(logSize m b:ℝ))*mass m := by gcongr <;> first | assumption | (unfold mass;positivity)
    _=6*baseConstant*(logSize m b:ℝ)*mass m := by ring

theorem row_bound (m b : ℕ) (hm : 2 ≤ m) :
    (NLABrentKungRawLaurentRowProgram.rawRowClock 4 m:ℝ) ≤
      24*baseConstant*(logSize m b:ℝ)*mass m := by
  have h:=NLABrentKungRawLaurentRowRuntime.rawRowClock_bound 2 m (by decide) (by omega)
  have he : NLAPolynomialClientRuntime.exponent 2=(3/2:ℝ) := by norm_num [NLAPolynomialClientRuntime.exponent]
  have hl:=log_bound m b (m+1) (by unfold inputSize;omega)
  have hs:=scaled_rpow_bound 2 m (m+1) (by decide) (by omega)
  norm_num only [Nat.cast_ofNat] at hs
  have hb:=base_bounds.2.2.2.2.1
  have hnon : 0 ≤ baseConstant := by linarith [base_bounds.1]
  calc
    _ ≤ NLABrentKungRawLaurentRowRuntime.clockConstant 2*((Nat.clog 2 (m+1):ℝ)+2)*((m+1:ℕ):ℝ)^(3/2:ℝ) := by
      simpa only [show 2^2=4 from rfl,he] using h
    _ ≤ baseConstant*(6*(logSize m b:ℝ))*(4*mass m) := by
      apply mul_le_mul _ hs (by positivity) (mul_nonneg hnon (by positivity))
      exact mul_le_mul hb hl (by positivity) hnon
    _=24*baseConstant*(logSize m b:ℝ)*mass m := by ring

theorem exp_bound (m b k : ℕ) (hm : 2 ≤ m) (hk : k ≤ m) :
    (NLAPolynomialExpExecution.expClock 4 (k+1) (k+1):ℝ) ≤
      576*baseConstant*(logSize m b:ℝ)^2*mass m := by
  have h:=NLAPolynomialExpRuntime.expClock_bound 2 (k+1) (k+1) (by decide)
  have he : NLAPolynomialClientRuntime.exponent 2=(3/2:ℝ) := by norm_num [NLAPolynomialClientRuntime.exponent]
  have hU : k+1+(k+1)+2 ≤ 4*m := by omega
  have hl:=log_bound m b (k+1+(k+1)+2) (by unfold inputSize;omega)
  have hs:=scaled_rpow_bound 4 m (k+1+(k+1)+2) (by decide) hU
  have hb:=base_bounds.2.2.2.2.2
  have hnon : 0 ≤ baseConstant := by linarith [base_bounds.1]
  calc
    _ ≤ NLAPolynomialExpRuntime.clockConstant 2*((Nat.clog 2 (k+1+(k+1)+2):ℝ)+1)^2*
        ((k+1+(k+1)+2:ℕ):ℝ)^(3/2:ℝ) := by
      simpa only [show 2^2=4 from rfl,he] using h
    _ ≤ baseConstant*(6*(logSize m b:ℝ))^2*((4:ℝ)^2*mass m) := by gcongr <;> linarith
    _=576*baseConstant*(logSize m b:ℝ)^2*mass m := by ring

theorem gcd_term_bound (m b : ℕ) (hm : 2 ≤ m) :
    NLAPolynomialFullGcdOuterRate.monicClockConstant 2*
      ((Nat.clog 2 (4*m+3):ℝ)+1)^3*((4*m+2:ℕ):ℝ)^NLAPolynomialHalfGcdProductGrowth.exponent 2 ≤
      5400*baseConstant*(logSize m b:ℝ)^3*mass m := by
  have he : NLAPolynomialHalfGcdProductGrowth.exponent 2=(3/2:ℝ) := by norm_num [NLAPolynomialHalfGcdProductGrowth.exponent]
  have hl:=log_bound m b (4*m+3) (by unfold inputSize;omega)
  have hs:=scaled_rpow_bound 5 m (4*m+2) (by decide) (by omega)
  have hb:=base_bounds.2.2.1
  have hnon : 0 ≤ baseConstant := by linarith [base_bounds.1]
  rw [he]
  calc
    _ ≤ baseConstant*(6*(logSize m b:ℝ))^3*((5:ℝ)^2*mass m) := by gcongr <;> linarith
    _=5400*baseConstant*(logSize m b:ℝ)^3*mass m := by ring

end NLABalancedRecoveryClockLeaves
end
