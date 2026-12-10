module

public import SpectralRegularisation.Implementation.BrentKungRawLaurentRowCallerWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawLaurentRowRuntime
open NLABrentKungRawLaurentRowProgram NLAPolynomialClientRuntime

def clockConstant (a : ℕ) : ℝ := NLABrentKungLaurentPreparationRuntime.clockConstant a+
  NLABrentKungLaurentRowRuntime.clockConstant a+53

theorem clockConstant_positive (a : ℕ) : 0<clockConstant a := by
  have hP := NLABrentKungLaurentPreparationRuntime.clockConstant_positive a
  have hR := NLABrentKungLaurentRowRuntime.clockConstant_positive a
  unfold clockConstant
  positivity

theorem rawRowClock_bound (a e : ℕ) (ha : 0<a) (he : 0<e) :
    (rawRowClock (2^a) e:ℝ)≤clockConstant a*((Nat.clog 2 (e+1):ℝ)+2)*
      ((e+1:ℕ):ℝ)^exponent a := by
  let K : ℝ := (Nat.clog 2 (e+1):ℝ)+2
  let V : ℝ := ((e+1:ℕ):ℝ)^exponent a
  let CP := NLABrentKungLaurentPreparationRuntime.clockConstant a
  let CR := NLABrentKungLaurentRowRuntime.clockConstant a
  have hCP : 0<CP := NLABrentKungLaurentPreparationRuntime.clockConstant_positive a
  have hCR : 0<CR := NLABrentKungLaurentRowRuntime.clockConstant_positive a
  have hExponent : 0≤exponent a := (by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a)
  have hK : 1≤K := by
    dsimp [K]
    have h : (0:ℝ)≤Nat.clog 2 (e+1) := Nat.cast_nonneg _
    linarith
  have hV : 1≤V := Real.one_le_rpow (by exact_mod_cast (show 1≤e+1 by omega))
    ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a))
  have hEV : (e:ℝ)≤V := by
    have h : (e:ℝ)≤((e+1:ℕ):ℝ) := by exact_mod_cast (show e≤e+1 by omega)
    exact h.trans (natural_le_power a (e+1) (by omega))
  have hPreparation : (NLABrentKungLaurentPreparationProgram.preparationClock (2^a) e:ℝ)≤CP*K*V := by
    have h := NLABrentKungLaurentPreparationRuntime.preparationClock_bound a e ha
    apply h.trans
    change CP*((Nat.clog 2 (e+1):ℝ)+1)*V≤CP*K*V
    gcongr
    dsimp [K]
    linarith
  have hRow : (NLABrentKungLaurentRowProgram.rowClock (2^a) e
      (NLABrentKungLaurentPreparationProgram.capacity e):ℝ)≤CR*K*V := by
    have h := NLABrentKungLaurentRowRuntime.rowClock_bound a e _ ha he rfl
    apply h.trans
    change CR*((Nat.clog 2 e:ℝ)+2)*(e:ℝ)^exponent a≤CR*K*V
    have hLog : (Nat.clog 2 e:ℝ)≤Nat.clog 2 (e+1) := by
      exact_mod_cast Nat.clog_mono_right 2 (by omega : e≤e+1)
    have hPow : (e:ℝ)^exponent a≤((e+1:ℕ):ℝ)^exponent a :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show e≤e+1 by omega)) hExponent
    have hLogTwo : (Nat.clog 2 e:ℝ)+2≤(Nat.clog 2 (e+1):ℝ)+2 := by linarith
    calc
      _≤CR*((Nat.clog 2 (e+1):ℝ)+2)*(e:ℝ)^exponent a :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLogTwo hCR.le) (by positivity)
      _≤CR*K*V := mul_le_mul_of_nonneg_left hPow (by positivity)
  have hTail : 13*(e:ℝ)+40≤53*K*V := by
    have hKV : V≤K*V := by nlinarith only [hK,hV]
    nlinarith only [hEV,hV,hKV]
  have hExpansion : (rawRowClock (2^a) e:ℝ)=
      (NLABrentKungLaurentPreparationProgram.preparationClock (2^a) e:ℝ)+
      (NLABrentKungLaurentRowProgram.rowClock (2^a) e
        (NLABrentKungLaurentPreparationProgram.capacity e):ℝ)+13*(e:ℝ)+40 := by
    simp only [rawRowClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [hExpansion]
  change _≤(CP+CR+53)*K*V
  nlinarith only [hPreparation,hRow,hTail]

theorem fixed_seven_bound (e : ℕ) (he : 0<e) :
    (rawRowClock (2^7) e:ℝ)≤clockConstant 7*((Nat.clog 2 (e+1):ℝ)+2)*
      ((e+1:ℕ):ℝ)^(8/7:ℝ) := by
  simpa only [exponent,Nat.cast_ofNat,show (1+(7:ℝ)⁻¹)=(8/7:ℝ) by norm_num] using
    rawRowClock_bound 7 e (by decide) he

end NLABrentKungRawLaurentRowRuntime
