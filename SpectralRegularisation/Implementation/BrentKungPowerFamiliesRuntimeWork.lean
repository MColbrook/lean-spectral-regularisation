module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesCallerWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerFamiliesRuntime
open NLABrentKungPowerFamiliesProgram NLAPolynomialClientRuntime

def clockConstant (a : ℕ) : ℝ :=
  2*NLABrentKungPowerTableRuntime.clockConstant a+NLABrentKungLaurentTableRuntime.clockConstant a+100

theorem clockConstant_positive (a : ℕ) : 0<clockConstant a := by
  have := NLABrentKungPowerTableRuntime.clockConstant_positive a
  have := NLABrentKungLaurentTableRuntime.clockConstant_positive a
  unfold clockConstant
  positivity

theorem familiesClock_weighted (a e : ℕ) (ha : 0<a) (he : 0<e) :
    (familiesClock (2^a) e:ℝ)≤clockConstant a*((side e:ℝ)+1)*
      ((Nat.clog 2 (e+1):ℝ)+2)*((e+1:ℕ):ℝ)^exponent a := by
  let E : ℝ := (e+1:ℕ)
  let S : ℝ := (side e:ℝ)+1
  let L : ℝ := (Nat.clog 2 (e+1):ℝ)+2
  let V : ℝ := E^exponent a
  let Z : ℝ := S*L*V
  have hE : 1≤E := by dsimp [E];exact_mod_cast (show 1≤e+1 by omega)
  have hS : 1≤S := by dsimp [S];have := Nat.cast_nonneg (side e) (α:=ℝ);linarith
  have hL : 1≤L := by dsimp [L];have := Nat.cast_nonneg (Nat.clog 2 (e+1)) (α:=ℝ);linarith
  have hEV : E≤V := natural_le_power a (e+1) (by omega)
  have hV : 1≤V := hE.trans hEV
  have hCp := NLABrentKungPowerTableRuntime.clockConstant_positive a
  have hExp : 0≤exponent a := by have := exponent_ge_one a;linarith
  have hZ : S*E≤Z := by
    have hVL : V≤L*V := by nlinarith only [hL,hV]
    have hBound := (mul_le_mul_of_nonneg_left hEV (by linarith : 0≤S)).trans
      (mul_le_mul_of_nonneg_left hVL (by linarith : 0≤S))
    simpa only [Z,mul_assoc] using hBound
  have hLZ : L≤Z := by
    have hSV : 1≤S*V := by simpa using mul_le_mul hS hV (by norm_num : (0:ℝ)≤1) (by linarith : 0≤S)
    calc
      L=L*1 := by ring
      _≤L*(S*V) := mul_le_mul_of_nonneg_left hSV (by linarith)
      _=Z := by dsimp [Z];ring
  have hBaby := NLABrentKungPowerTableRuntime.tableClock_bound a e (side e) ha he
  have hBabyPad : (NLABrentKungPowerTableProgram.tableClock (2^a) e (side e):ℝ)≤
      NLABrentKungPowerTableRuntime.clockConstant a*Z := by
    apply hBaby.trans
    dsimp [Z,S,L,V,E]
    simp only [mul_assoc]
    gcongr <;> first | exact_mod_cast Nat.clog_mono_right 2 (Nat.le_succ e) | exact_mod_cast Nat.le_succ e | positivity
  have hGiant := NLABrentKungPowerTableRuntime.tableClock_bound a e (side e-1) ha he
  have hGiantPad : (NLABrentKungPowerTableProgram.tableClock (2^a) e (side e-1):ℝ)≤
      NLABrentKungPowerTableRuntime.clockConstant a*Z := by
    apply hGiant.trans
    dsimp [Z,S,L,V,E]
    simp only [mul_assoc]
    gcongr <;> first | exact_mod_cast Nat.sub_le (side e) 1 | exact_mod_cast Nat.clog_mono_right 2 (Nat.le_succ e) | exact_mod_cast Nat.le_succ e | positivity
  have hLaurent : (NLABrentKungLaurentTableProgram.tableClock (2^a) e (side e):ℝ)≤
      NLABrentKungLaurentTableRuntime.clockConstant a*Z := by
    simpa only [Z,S,L,V,E,mul_assoc] using
      NLABrentKungLaurentTableRuntime.tableClock_bound a e (side e) ha he
  have hTranspose : (NLAOrdinaryRectangularTransposeProgram.transposeClock (side e) e:ℝ)≤21*Z := by
    have hNat := NLAOrdinaryRectangularTransposeExecution.transposeClock_le_linear (side e) e
    have hReal : (NLAOrdinaryRectangularTransposeProgram.transposeClock (side e) e:ℝ)≤
        21*((side e:ℝ)*(e:ℝ)+(e:ℝ)+1) := by exact_mod_cast hNat
    have hSmall : (side e:ℝ)*(e:ℝ)+(e:ℝ)+1≤S*E := by
      dsimp [S,E]
      push_cast
      have := Nat.cast_nonneg (side e) (α:=ℝ)
      nlinarith
    linarith only [hReal,hSmall,hZ]
  have hLog : (Nat.clog 4 (e+1):ℝ)≤L := by
    have h := Nat.clog_anti_left (n:=e+1) (by decide : 1<2) (by decide : 2≤4)
    have hc : (Nat.clog 4 (e+1):ℝ)≤Nat.clog 2 (e+1) := by exact_mod_cast h
    dsimp [L]
    linarith
  have hTail : 4*(Nat.clog 4 (e+1):ℝ)+70≤74*Z := by linarith only [hLog,hL,hLZ]
  have hExpansion : (familiesClock (2^a) e:ℝ)=4*(Nat.clog 4 (e+1):ℝ)+
      (NLABrentKungPowerTableProgram.tableClock (2^a) e (side e):ℝ)+
      (NLABrentKungPowerTableProgram.tableClock (2^a) e (side e-1):ℝ)+
      (NLAOrdinaryRectangularTransposeProgram.transposeClock (side e) e:ℝ)+
      (NLABrentKungLaurentTableProgram.tableClock (2^a) e (side e):ℝ)+70 := by
    simp only [familiesClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have hNonnegative : 0≤Z := by dsimp [Z];positivity
  have hAll : (familiesClock (2^a) e:ℝ)≤clockConstant a*Z := by
    rw [hExpansion]
    unfold clockConstant
    nlinarith only [hBabyPad,hGiantPad,hLaurent,hTranspose,hTail,hNonnegative]
  simpa only [Z,S,L,V,E,mul_assoc] using hAll

theorem familiesClock_bound (a e : ℕ) (ha : 0<a) (he : 0<e)
    (hSquare : side e*side e≤4*max 1 e) :
    (familiesClock (2^a) e:ℝ)≤3*clockConstant a*((Nat.clog 2 (e+1):ℝ)+2)*
      ((e+1:ℕ):ℝ)^(exponent a+1/2) := by
  let E : ℝ := (e+1:ℕ)
  have hE : 1≤E := by dsimp [E];exact_mod_cast (show 1≤e+1 by omega)
  have hE0 : 0≤E := by linarith
  have hSqrt : 0≤Real.sqrt E := Real.sqrt_nonneg _
  have hSqrtSquare : (Real.sqrt E)^2=E := Real.sq_sqrt hE0
  have hSqrtOne : 1≤Real.sqrt E := by nlinarith
  have hSideNonnegative : (0:ℝ)≤side e := Nat.cast_nonneg _
  have hSquareReal : (side e:ℝ)^2≤4*E := by
    rw [Nat.max_eq_right he] at hSquare
    have h : (side e:ℝ)^2≤4*(e:ℝ) := by
      exact_mod_cast (show (side e)^2≤4*e by simpa only [pow_two] using hSquare)
    dsimp [E]
    push_cast
    linarith
  have hSideBound : (side e:ℝ)+1≤3*Real.sqrt E := by nlinarith
  have hBase := familiesClock_weighted a e ha he
  have hC := clockConstant_positive a
  have hPadded : clockConstant a*((side e:ℝ)+1)*((Nat.clog 2 (e+1):ℝ)+2)*E^exponent a≤
      clockConstant a*(3*Real.sqrt E)*((Nat.clog 2 (e+1):ℝ)+2)*E^exponent a := by
    gcongr <;> positivity
  have hProduct : Real.sqrt E*E^exponent a=E^(exponent a+1/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add (by linarith : 0<E)]
    congr 1
    ring
  calc
    (familiesClock (2^a) e:ℝ)≤clockConstant a*(3*Real.sqrt E)*((Nat.clog 2 (e+1):ℝ)+2)*E^exponent a :=
      hBase.trans hPadded
    _=3*clockConstant a*((Nat.clog 2 (e+1):ℝ)+2)*(Real.sqrt E*E^exponent a) := by ring
    _=3*clockConstant a*((Nat.clog 2 (e+1):ℝ)+2)*E^(exponent a+1/2) := by rw [hProduct]

theorem fixed_seven_bound (e : ℕ) (he : 0<e) (hSquare : side e*side e≤4*max 1 e) :
    (familiesClock (2^7) e:ℝ)≤3*clockConstant 7*((Nat.clog 2 (e+1):ℝ)+2)*
      ((e+1:ℕ):ℝ)^(23/14:ℝ) := by
  simpa only [exponent,Nat.cast_ofNat,show (1+(7:ℝ)⁻¹+1/2)=(23/14:ℝ) by norm_num] using
    familiesClock_bound 7 e (by decide) he hSquare

end NLABrentKungPowerFamiliesRuntime
