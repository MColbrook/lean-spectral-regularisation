module

public import SpectralRegularisation.Implementation.BrentKungLaurentTableCallerWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentTableRuntime
open NLABrentKungLaurentTableProgram NLAPolynomialClientRuntime

def clockConstant (a : ℕ) : ℝ := NLABrentKungRawLaurentRowRuntime.clockConstant a+38

theorem clockConstant_positive (a : ℕ) : 0<clockConstant a := by
  have h := NLABrentKungRawLaurentRowRuntime.clockConstant_positive a
  unfold clockConstant
  positivity

theorem tableClock_bound (a e rows : ℕ) (ha : 0<a) (he : 0<e) :
    (tableClock (2^a) e rows:ℝ)≤clockConstant a*((rows:ℝ)+1)*
      ((Nat.clog 2 (e+1):ℝ)+2)*((e+1:ℕ):ℝ)^exponent a := by
  let C := NLABrentKungRawLaurentRowRuntime.clockConstant a
  let R : ℝ := rows
  let L : ℝ := ((Nat.clog 2 (e+1):ℝ)+2)*((e+1:ℕ):ℝ)^exponent a
  have hC : 0<C := NLABrentKungRawLaurentRowRuntime.clockConstant_positive a
  have hR : 0≤R := Nat.cast_nonneg _
  have hK : 1≤((Nat.clog 2 (e+1):ℝ)+2) := by
    have h : (0:ℝ)≤Nat.clog 2 (e+1) := Nat.cast_nonneg _
    linarith
  have hV : 1≤((e+1:ℕ):ℝ)^exponent a := Real.one_le_rpow (by exact_mod_cast (show 1≤e+1 by omega))
    ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a))
  have hL : 1≤L := by
    dsimp [L]
    simpa only [one_mul] using mul_le_mul hK hV (by norm_num : (0:ℝ)≤1) (by linarith : (0:ℝ)≤(Nat.clog 2 (e+1):ℝ)+2)
  have hRaw : (NLABrentKungRawLaurentRowProgram.rawRowClock (2^a) e:ℝ)≤C*L := by
    simpa only [mul_assoc] using NLABrentKungRawLaurentRowRuntime.rawRowClock_bound a e ha he
  have hInside : (NLABrentKungRawLaurentRowProgram.rawRowClock (2^a) e:ℝ)+14≤(C+14)*L := by
    nlinarith only [hRaw,hL]
  have hTimes := mul_le_mul_of_nonneg_left hInside hR
  have hTail : (24:ℝ)≤24*L := by linarith only [hL]
  have hAll : R*((C+14)*L)+24*L≤(C+38)*(R+1)*L := by
    have hExtra : 0≤(24*R+C+14)*L := by positivity
    nlinarith only [hExtra]
  have hExpansion : (tableClock (2^a) e rows:ℝ)=
      R*((NLABrentKungRawLaurentRowProgram.rawRowClock (2^a) e:ℝ)+14)+24 := by
    simp only [tableClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,R]
  rw [hExpansion]
  have hTotal : R*((NLABrentKungRawLaurentRowProgram.rawRowClock (2^a) e:ℝ)+14)+24≤(C+38)*(R+1)*L := by
    linarith only [hTimes,hTail,hAll]
  simpa only [clockConstant,C,R,L,mul_assoc] using hTotal

theorem fixed_seven_bound (e rows : ℕ) (he : 0<e) :
    (tableClock (2^7) e rows:ℝ)≤clockConstant 7*((rows:ℝ)+1)*
      ((Nat.clog 2 (e+1):ℝ)+2)*((e+1:ℕ):ℝ)^(8/7:ℝ) := by
  simpa only [exponent,Nat.cast_ofNat,show (1+(7:ℝ)⁻¹)=(8/7:ℝ) by norm_num] using
    tableClock_bound 7 e rows (by decide) he

end NLABrentKungLaurentTableRuntime
