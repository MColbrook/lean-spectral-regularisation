module

public import SpectralRegularisation.Implementation.PolynomialMatrixCoefficientCallerWork

@[expose] public section

/-! Honest fixed-Toom coefficient-degree rate. The extra degree exponent
1/M is explicit; this is not an all-width displacement-product bound. -/
noncomputable section
namespace NLAPolynomialMatrixCoefficientRuntime
open NLAPolynomialMatrixCoefficientData NLAPolynomialMatrixCoefficientExecution

def clockConstant (M : ℕ) (pointConstant : ℝ) : ℝ :=
  (2*NLAPolynomialArrayEvaluationRuntime.clockConstant M+
    NLAPolynomialArrayInterpolationRuntime.clockConstant M)*
      (4:ℝ)^NLAPolynomialClientRuntime.exponent M+2*pointConstant+30

theorem coefficient_clock_bound_separated (M q R : ℕ) (hM : 0<M) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) :
    ∃ ω C : ℝ, 2<ω ∧ ω<(119/50:ℝ) ∧ 0<C ∧ ∀ k N : ℕ,
      (coefficientClock (2^M) q R k N:ℝ) ≤
        C*((Nat.clog 2 (N+2):ℝ)+8)^2*
          (((k*k+1:ℕ):ℝ)*(N+2:ℕ)^NLAPolynomialClientRuntime.exponent M+
            (N+2:ℕ)*(max 1 k:ℕ)^ω) := by
  obtain ⟨ω,Cp,hω,hωp,hCp,hPoint⟩ :=
    NLAPolynomialMatrixPointRuntime.point_clock_bound q R (119/50) hq hRank hGap (by norm_num)
  have hCE := NLAPolynomialArrayEvaluationRuntime.clockConstant_positive M
  have hCI := NLAPolynomialArrayInterpolationRuntime.clockConstant_positive M
  refine ⟨ω,clockConstant M Cp,hω,hωp,?_,?_⟩
  · unfold clockConstant
    positivity
  intro k N
  let S : ℕ := N+2
  let U : ℝ := (max 1 k:ℕ)^ω
  let F : ℝ := ((Nat.clog 2 S:ℝ)+8)^2
  let V : ℝ := (S:ℝ)^NLAPolynomialClientRuntime.exponent M
  let Q : ℝ := (4:ℝ)^NLAPolynomialClientRuntime.exponent M
  let T : ℝ := F*V
  have hS : 2 ≤ S := by dsimp only [S];omega
  have hU : 1 ≤ U := Real.one_le_rpow (by exact_mod_cast (le_max_left 1 k)) (by linarith)
  have hF : 1 ≤ F := by
    have h : (0:ℝ) ≤ Nat.clog 2 S := Nat.cast_nonneg _
    dsimp only [F]
    nlinarith
  have hV : (S:ℝ) ≤ V := NLAPolynomialClientRuntime.natural_le_power M S (by omega)
  have hV0 : 0 ≤ V := by dsimp only [V];positivity
  have hQ : 0<Q := by dsimp only [Q];positivity
  have hVT : V ≤ T := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hF hV0)
  have hT : 2 ≤ T := by
    have hs : (2:ℝ) ≤ S := by exact_mod_cast hS
    linarith
  have hSizeEval : N+samples N+2 ≤ 4*S := by dsimp only [samples,S];omega
  have hSizeInterp : samples N+2 ≤ 4*S := by dsimp only [samples,S];omega
  have hPower (n : ℕ) (hn : n ≤ 4*S) :
      (n:ℝ)^NLAPolynomialClientRuntime.exponent M ≤ Q*V := by
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ n)
      (by exact_mod_cast hn : (n:ℝ) ≤ 4*(S:ℝ))
      ((by norm_num : (0:ℝ) ≤ 1).trans (NLAPolynomialClientRuntime.exponent_ge_one M))
    simpa only [Q,V,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity : (0:ℝ) ≤ S)] using h
  have hLog (n : ℕ) (hn : n ≤ 4*S) : Nat.clog 2 n ≤ Nat.clog 2 S+2 := by
    have hs := Nat.le_pow_clog (by decide : 1<2) S
    have hPower : n ≤ 2^(Nat.clog 2 S+2) := by rw [pow_add];norm_num;omega
    exact Nat.clog_le_of_le_pow hPower
  have hEvalLog : ((Nat.clog 2 (N+samples N+2):ℝ)+4)^2 ≤ F := by
    have h := hLog _ hSizeEval
    have h' : (Nat.clog 2 (N+samples N+2):ℝ) ≤ (Nat.clog 2 S:ℝ)+2 := by exact_mod_cast h
    dsimp only [F]
    nlinarith [show (0:ℝ) ≤ Nat.clog 2 (N+samples N+2) by positivity,
      show (0:ℝ) ≤ Nat.clog 2 S by positivity]
  have hInterpLog : ((Nat.clog 2 (samples N+2):ℝ)+6)^2 ≤ F := by
    have h := hLog _ hSizeInterp
    have h' : (Nat.clog 2 (samples N+2):ℝ) ≤ (Nat.clog 2 S:ℝ)+2 := by exact_mod_cast h
    dsimp only [F]
    nlinarith [show (0:ℝ) ≤ Nat.clog 2 (samples N+2) by positivity,
      show (0:ℝ) ≤ Nat.clog 2 S by positivity]
  have hScale (C l p : ℝ) (hC : 0 ≤ C) (hl0 : 0 ≤ l) (hp0 : 0 ≤ p)
      (hl : l ≤ F) (hp : p ≤ Q*V) :
      C*(k*k+1:ℕ)*l*p ≤ C*(k*k+1:ℕ)*Q*T := by
    calc
      _ ≤ C*(k*k+1:ℕ)*F*(Q*V) := by gcongr
      _ = C*(k*k+1:ℕ)*Q*T := by dsimp only [T];ring
  have hEval : (((k*k)*(NLAPolynomialMultipointExecution.multipointClock (2^M) N (samples N)+19*samples N+34)+14:ℕ):ℝ) ≤
      NLAPolynomialArrayEvaluationRuntime.clockConstant M*(k*k+1:ℕ)*Q*T := by
    exact (NLAPolynomialArrayEvaluationRuntime.total_clock_bound M (k*k) N (samples N) hM).trans
      (by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
        hScale _ _ _ hCE.le (sq_nonneg _) (Real.rpow_nonneg (by positivity) _) hEvalLog (hPower _ hSizeEval))
  have hInterp : (((k*k)*(NLAPolynomialInterpolationExecution.interpolationClock (2^M) (samples N)+30*samples N+45)+19:ℕ):ℝ) ≤
      NLAPolynomialArrayInterpolationRuntime.clockConstant M*(k*k+1:ℕ)*Q*T := by
    exact (NLAPolynomialArrayInterpolationRuntime.total_clock_bound M (k*k) (samples N) hM).trans
      (by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
        hScale _ _ _ hCI.le (sq_nonneg _) (Real.rpow_nonneg (by positivity) _) hInterpLog (hPower _ hSizeInterp))
  have hPointCount : (samples N:ℝ)+1 ≤ 2*(S:ℝ) := by dsimp only [samples,S];push_cast;linarith
  have hPointBound : ((samples N*(NLAUniformMatrixRoot.rootClock q R k+22*(k*k)+39)+21:ℕ):ℝ) ≤ 2*Cp*(S:ℝ)*U := by
    have h := hPoint k (samples N)
    change _ ≤ Cp*((samples N:ℝ)+1)*U at h
    apply h.trans
    calc
      _ = Cp*U*((samples N:ℝ)+1) := by ring
      _ ≤ Cp*U*(2*(S:ℝ)) := mul_le_mul_of_nonneg_left hPointCount (by positivity)
      _ = 2*Cp*(S:ℝ)*U := by ring
  have hConstant : (60:ℝ) ≤ 30*(S:ℝ)*U := by
    have hs : (2:ℝ) ≤ S := by exact_mod_cast hS
    have h := mul_le_mul hs hU (by norm_num : (0:ℝ) ≤ 1) (by positivity : (0:ℝ) ≤ S)
    nlinarith
  change (coefficientClock (2^M) q R k N:ℝ) ≤ clockConstant M Cp*F*((k*k+1:ℕ)*V+(S:ℝ)*U)
  push_cast at hEval hInterp hPointBound
  have hTotal : (coefficientClock (2^M) q R k N:ℝ) ≤
      (2*NLAPolynomialArrayEvaluationRuntime.clockConstant M+
        NLAPolynomialArrayInterpolationRuntime.clockConstant M)*Q*(k*k+1:ℕ)*T+
        (2*Cp+30)*(S:ℝ)*U := by
    simp only [coefficientClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    nlinarith only [hEval,hInterp,hPointBound,hConstant]
  let Cm := (2*NLAPolynomialArrayEvaluationRuntime.clockConstant M+
    NLAPolynomialArrayInterpolationRuntime.clockConstant M)*Q
  let Cs := 2*Cp+30
  have hCm : 0 ≤ Cm := by dsimp only [Cm];positivity
  have hCs : 0 ≤ Cs := by dsimp only [Cs];positivity
  have hFirst : Cm*(k*k+1:ℕ)*T ≤ (Cm+Cs)*(k*k+1:ℕ)*T := by
    have h := mul_le_mul_of_nonneg_right (show Cm ≤ Cm+Cs by linarith)
      (show 0 ≤ (k*k+1:ℕ)*T by positivity)
    simpa only [mul_assoc] using h
  have hSecond : Cs*(S:ℝ)*U ≤ (Cm+Cs)*F*(S:ℝ)*U := by
    have hScale := mul_le_mul_of_nonneg_left hF (show 0 ≤ Cm+Cs by positivity)
    have hCoeff : Cs ≤ (Cm+Cs)*F := by nlinarith only [hScale,hCm]
    have h := mul_le_mul_of_nonneg_right hCoeff (show 0 ≤ (S:ℝ)*U by positivity)
    simpa only [mul_assoc] using h
  exact hTotal.trans ((add_le_add hFirst hSecond).trans_eq (by dsimp only [Cm,Cs,clockConstant,Q,T];ring))

end NLAPolynomialMatrixCoefficientRuntime
