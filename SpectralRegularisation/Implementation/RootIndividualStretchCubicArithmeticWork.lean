module

public import SpectralRegularisation.Implementation.RootIndividualLoopPricedCountWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootIndividualReference

/-- Convert the actual individual-update count and charged trace to cubic work. -/
theorem counted_stretch_cubic {n L k ticks : ℕ} (C : ℝ) (C0 : 0≤C) (hL : 1≤L)
    (count : k≤200*n*L)
    (clock : (ticks:ℝ)≤((3000027*(n+1)^2*L+300*(n+1)^2+2:ℕ):ℝ)+
      (k:ℝ)*(C*((n:ℝ)+1)^2*(L:ℝ)^11+4)+3) :
    (ticks:ℝ)≤(200*(C+4)+3002000)*((n:ℝ)+1)^3*(L:ℝ)^12 := by
  let N:=(n:ℝ)+1
  let M:=(L:ℝ)
  let A:=N^2*M^11
  let B:=N^3*M^12
  have n0 : (0:ℝ)≤n:=Nat.cast_nonneg _
  have N1 : 1≤N:=by dsimp only [N];linarith
  have M1 : 1≤M:=by dsimp only [M];exact_mod_cast hL
  have A1 : 1≤A:=by
    calc
      1≤N^2:=one_le_pow₀ N1
      _≤N^2*M^11:=le_mul_of_one_le_right (by positivity) (one_le_pow₀ M1)
  have B1 : 1≤B:=by
    calc
      1≤N^3:=one_le_pow₀ N1
      _≤N^3*M^12:=le_mul_of_one_le_right (by positivity) (one_le_pow₀ M1)
  have n2m : N^2*M≤B:=by
    exact mul_le_mul (pow_le_pow_right₀ N1 (by decide : 2≤3))
      (by simpa only [pow_one] using pow_le_pow_right₀ M1 (by decide : 1≤12))
      (by linarith) (by positivity)
  have n2 : N^2≤B:=by
    exact (le_mul_of_one_le_right (by positivity : 0≤N^2) M1).trans n2m
  have nc : (n:ℝ)≤N:=by dsimp only [N];linarith
  have factor : (n:ℝ)*M*A≤B:=by
    calc
      _=((n:ℝ)*N^2)*M^12:=by dsimp only [A];ring
      _≤(N*N^2)*M^12:=by gcongr
      _=B:=by dsimp only [B];ring
  have kc : (k:ℝ)≤200*(n:ℝ)*M:=by dsimp only [M];exact_mod_cast count
  have up : C*A+4≤(C+4)*A:=by nlinarith only [A1]
  have product:=(mul_le_mul kc up (by positivity : 0≤C*A+4) (by positivity : 0≤200*(n:ℝ)*M))
  have calls : (k:ℝ)*(C*A+4)≤200*(C+4)*B:=by
    calc
      _≤200*(n:ℝ)*M*((C+4)*A):=product
      _=(200*(C+4))*((n:ℝ)*M*A):=by ring
      _≤_:=mul_le_mul_of_nonneg_left factor (by positivity)
  have p1:=mul_le_mul_of_nonneg_left n2m (by norm_num : (0:ℝ)≤3000027)
  have p2:=mul_le_mul_of_nonneg_left n2 (by norm_num : (0:ℝ)≤300)
  have p3 : (2:ℝ)≤2*B:=by nlinarith only [B1]
  have prefixBound : 3000027*N^2*M+300*N^2+2≤3000329*B:=by nlinarith only [p1,p2,p3]
  have stop : (3:ℝ)≤3*B:=by nlinarith only [B1]
  have realClock : (ticks:ℝ)≤3000027*N^2*M+300*N^2+2+(k:ℝ)*(C*A+4)+3:=by
    simpa only [N,M,A,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,mul_assoc] using clock
  have total : (ticks:ℝ)≤(200*(C+4)+3000332)*B:=by nlinarith only [realClock,prefixBound,calls,stop]
  have upper : (200*(C+4)+3000332)*B≤(200*(C+4)+3002000)*B:=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith only [B1])
  simpa only [B,N,M,mul_assoc] using total.trans upper

end NLARootIndividualReference
end
