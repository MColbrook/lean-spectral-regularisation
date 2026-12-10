module

/- Actual complete interpolation clock under the fixed Toom exponent.
   This is a fixed 1+1/M rate with logarithmic factors, not a quasilinear claim. -/
public import SpectralRegularisation.Implementation.PolynomialInterpolationExecutionWork
public import SpectralRegularisation.Implementation.PolynomialWeightedTreeRuntimeWork
public import SpectralRegularisation.Implementation.PolynomialMultipointRuntimeWork

@[expose] public section

noncomputable section
namespace NLAPolynomialInterpolationRuntime
open NLAPolynomialClientRuntime

def clockConstant (M : ℕ) : ℝ := (NLAPolynomialMultipointRuntime.clockConstant M+
  2*NLAPolynomialProductTreeRuntime.levelConstant M+NLAPolynomialWeightedTreeRuntime.levelConstant M+430)*
  (4:ℝ)^exponent M

theorem interpolationClock_bound (M m : ℕ) (hM : 0<M) :
    (NLAPolynomialInterpolationExecution.interpolationClock (2^M) m:ℝ)≤
      clockConstant M*((Nat.clog 2 (m+2):ℝ)+6)^2*(m+2:ℕ)^exponent M := by
  let K := Nat.clog 2 m
  let L := 2^K
  let S := m+2
  let U := L+m+2
  let J : ℝ := Nat.clog 2 S
  let F : ℝ := J+6
  let V : ℝ := (S:ℝ)^exponent M
  let Q : ℝ := (4:ℝ)^exponent M
  let Ct := NLAPolynomialProductTreeRuntime.levelConstant M
  let Cw := NLAPolynomialWeightedTreeRuntime.levelConstant M
  let Cm := NLAPolynomialMultipointRuntime.clockConstant M
  have hS : 0<S := by dsimp [S];omega
  have hL : 0<L := pow_pos (by decide) _
  have hKJ : (K:ℝ)≤J := by
    dsimp only [K,J]
    exact_mod_cast Nat.clog_mono_right 2 (by dsimp [S];omega : m≤S)
  have hJ : 0≤J := Nat.cast_nonneg _
  have hF : 1≤F := by dsimp [F];linarith
  have hF2 : 1≤F^2 := by nlinarith only [hF]
  have hV : 1≤V := Real.one_le_rpow (by exact_mod_cast hS : (1:ℝ)≤S)
    ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one M))
  have hQ : 1≤Q := Real.one_le_rpow (by norm_num)
    ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one M))
  have hSV : (S:ℝ)≤V := natural_le_power M S (by omega)
  have hLSize : L≤2*S := by
    have h := NLAPolynomialMultipoint.paddedCount_upper m
    change L<2*max 1 m at h
    have hMax : max 1 m≤S := by dsimp [S];omega
    omega
  have hUSize : U≤4*S := by dsimp only [U,S] at *;omega
  have hLReal : (L:ℝ)≤2*V := by
    have h : (L:ℝ)≤2*(S:ℝ) := by exact_mod_cast hLSize
    linarith only [h,hSV]
  have hmReal : (m:ℝ)≤V := (by exact_mod_cast (show m≤S by dsimp [S];omega) : (m:ℝ)≤S).trans hSV
  have hPower (T : ℕ) (hT : T≤4*S) : (T:ℝ)^exponent M≤Q*V := by
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ)≤T)
      (by exact_mod_cast hT : (T:ℝ)≤4*(S:ℝ))
      ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one M))
    simpa only [Real.mul_rpow (by norm_num : (0:ℝ)≤4) (by positivity : (0:ℝ)≤S)] using h
  have hLPower := hPower L (by omega)
  have hUPower := hPower U hUSize
  have hPowS : S≤2^Nat.clog 2 S := Nat.le_pow_clog (by decide) S
  have hPowU : U≤2^(Nat.clog 2 S+2) := by rw [pow_add];norm_num;omega
  have hLogU : Nat.clog 2 U≤Nat.clog 2 S+2 := Nat.clog_le_of_le_pow hPowU
  have hLogReal : (Nat.clog 2 U:ℝ)+4≤F := by
    dsimp only [J,F]
    exact_mod_cast (by omega : Nat.clog 2 U+4≤Nat.clog 2 S+6)
  have hLogSquare : ((Nat.clog 2 U:ℝ)+4)^2≤F^2 := by
    nlinarith only [hLogReal,show (0:ℝ)≤Nat.clog 2 U by positivity,hF]
  have hCt : 0≤Ct := by
    dsimp [Ct,NLAPolynomialProductTreeRuntime.levelConstant]
    have h := multiplicationConstant_positive M
    positivity
  have hCw : 0≤Cw := by dsimp [Cw,NLAPolynomialWeightedTreeRuntime.levelConstant];positivity
  have hCm : 0<Cm := NLAPolynomialMultipointRuntime.clockConstant_positive M
  have hMP := NLAPolynomialMultipointRuntime.multipointClock_bound M L m hM
  have hMPBound : (NLAPolynomialMultipointExecution.multipointClock (2^M) L m:ℝ)≤Cm*F^2*Q*V := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hLogSquare hCm.le) hUPower
      (Real.rpow_nonneg (by positivity : (0:ℝ)≤U) _) (mul_nonneg hCm.le (sq_nonneg F))
    exact hMP.trans (by simpa only [Cm,U,mul_assoc] using h)
  have hKSmall : (K:ℝ)≤F^2 := by dsimp only [F];nlinarith only [hKJ,hJ,sq_nonneg J]
  have hMain : (K:ℝ)*(2*Ct+Cw)*(L:ℝ)^exponent M≤(2*Ct+Cw)*F^2*Q*V := by
    have h := mul_le_mul hKSmall hLPower (Real.rpow_nonneg (by positivity : (0:ℝ)≤L) _) (sq_nonneg F)
    have h' := mul_le_mul_of_nonneg_left h (show 0≤2*Ct+Cw by positivity)
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h'
  have hFScale := mul_le_mul_of_nonneg_left hV (sq_nonneg F)
  have hVScale := mul_le_mul_of_nonneg_right hF2 (show 0≤V by linarith)
  have hLinear : 12*(K:ℝ)+94*(L:ℝ)+31*(m:ℝ)+199≤430*F^2*Q*V := by
    have hNoQ : 12*(K:ℝ)+94*(L:ℝ)+31*(m:ℝ)+199≤430*F^2*V := by
      nlinarith only [hKSmall,hFScale,hVScale,hLReal,hmReal,hV]
    have hScale := mul_le_mul_of_nonneg_right hQ (show 0≤430*F^2*V by positivity)
    exact hNoQ.trans (by nlinarith only [hScale])
  have hTree := NLAPolynomialProductTreeRuntime.product_tree_bound M m hM
  have hWeighted := NLAPolynomialWeightedTreeRuntime.weighted_tree_bound M m hM
  have hLcast : (L:ℝ)=(2:ℝ)^K := by dsimp only [L];norm_cast
  rw [←hLcast] at hTree hWeighted
  change (NLAPolynomialInterpolationExecution.interpolationClock (2^M) m:ℝ)≤
    ((Cm+2*Ct+Cw+430)*Q)*F^2*V
  simp only [NLAPolynomialInterpolationExecution.interpolationClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  change (NLAPolynomialProductTreeRootExecution.treeClock (2^M) m:ℝ)+
    (NLAPolynomialMultipointExecution.multipointClock (2^M) L m:ℝ)+
    (NLAPolynomialWeightedTreeExecution.treeClock (2^M) m:ℝ)+13*(L:ℝ)+31*(m:ℝ)+70≤_
  nlinarith only [hTree,hWeighted,hMPBound,hMain,hLinear]

theorem clockConstant_positive (M : ℕ) : 0<clockConstant M := by
  have hMul := multiplicationConstant_positive M
  have hMP := NLAPolynomialMultipointRuntime.clockConstant_positive M
  unfold clockConstant NLAPolynomialWeightedTreeRuntime.levelConstant NLAPolynomialProductTreeRuntime.levelConstant
  positivity

theorem interpolationProgram_in_caller_cost (before after : DeterministicSpectralRegularisation.Program)
    (stop : DeterministicSpectralRegularisation.Instruction) (M m source valuesSource B : ℕ) (hM : 0<M)
    (points values : ℕ→ℂ) (hDistinct : Set.InjOn points (Finset.range m))
    (hPointBefore : source+2*m≤B) (hValuesBefore : valuesSource+2*m≤B)
    (s : DeterministicSpectralRegularisation.MachineState) (hpc : s.pc=before.length)
    (hm : s.indices 0=m) (hSource : s.indices 15=source) (hValuesSource : s.indices 16=valuesSource)
    (hB : s.indices 17=B)
    (hPoints : ∀ i<m, NLAPolynomialDegree.readComplex s.memory source i=points i)
    (hValues : ∀ i<m, NLAPolynomialDegree.readComplex s.memory valuesSource i=values i) :
    ∃ ticks final, DeterministicSpectralRegularisation.execute
      (DeterministicSpectralRegularisation.embedProgram before
        (NLAPolynomialInterpolationProgram.rootProgram (2^M)) after stop) ticks s=some final ∧
      (DeterministicSpectralRegularisation.embedProgram before
        (NLAPolynomialInterpolationProgram.rootProgram (2^M)) after stop)[final.pc]?=some stop ∧
      (ticks:ℝ)≤clockConstant M*((Nat.clog 2 (m+2):ℝ)+6)^2*(m+2:ℕ)^exponent M ∧
      final.indices 3114=2^Nat.clog 2 m+1 ∧
      (∀ c<final.indices 3114, NLAPolynomialDegree.readComplex final.memory (final.indices 3116) c=
        (NLAPolynomialInterpolationAlgebra.interpolant m points values).coeff c) ∧
      (NLAPolynomialInterpolationAlgebra.interpolant m points values).degree<(m:WithBot ℕ) ∧
      (∀ i<m, (NLAPolynomialInterpolationAlgebra.interpolant m points values).eval (points i)=values i) ∧
      (∀ i<m, NLAPolynomialDegree.readComplex final.memory source i=points i) ∧
      (∀ i<m, NLAPolynomialDegree.readComplex final.memory valuesSource i=values i) ∧
      (∀ z, z<B ∨ NLAPolynomialInterpolationLayout.endAddress (2^M) m B≤z → final.memory z=s.memory z) ∧
      (∀ r, 4040≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  have hk : 2≤(2:ℕ)^M := by
    have h := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 1≤M by omega)
    simpa only [pow_one] using h
  obtain ⟨ticks,final,he,hStop,hPc,ht,hCapacity,hCoeffs,hDegree,hEvals,hPointWords,hValueWords,hmemory,hi,hr⟩ :=
    NLAPolynomialInterpolationExecution.rootProgram_in_caller before after stop (2^M) m source valuesSource B hk points values
      hDistinct hPointBefore hValuesBefore s hpc hm hSource hValuesSource hB hPoints hValues
  have hClock := interpolationClock_bound M m hM
  exact ⟨ticks,final,he,hStop,(by exact_mod_cast ht : (ticks:ℝ)≤
    NLAPolynomialInterpolationExecution.interpolationClock (2^M) m).trans hClock,
    hCapacity,hCoeffs,hDegree,hEvals,hPointWords,hValueWords,hmemory,hi,hr⟩

end NLAPolynomialInterpolationRuntime
