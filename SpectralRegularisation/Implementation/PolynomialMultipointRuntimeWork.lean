module

/- Explicit fixed-exponent/polylog bound for the actual entire multipoint
   program; literal quasilinear source cost is not asserted. -/
public import SpectralRegularisation.Implementation.PolynomialProductTreeRuntimeWork

@[expose] public section

noncomputable section
namespace NLAPolynomialMultipointRuntime
open NLAPolynomialClientRuntime

def clockConstant (M : ℕ) : ℝ :=
  (NLAPolynomialProductTreeRuntime.levelConstant M+
    NLAPolynomialRemainderRuntime.levelConstant M+divisionConstant M+240)*(2:ℝ)^exponent M

theorem multipointClock_bound (M N m : ℕ) (hM : 0 < M) :
    (NLAPolynomialMultipointExecution.multipointClock (2^M) N m:ℝ) ≤
      clockConstant M*((Nat.clog 2 (N+m+2):ℝ)+4)^2*(N+m+2:ℕ)^exponent M := by
  let K := Nat.clog 2 m
  let L := 2^K
  let U := N+L+2
  let S := N+m+2
  let J : ℝ := Nat.clog 2 S
  let F : ℝ := J+4
  let V : ℝ := (S:ℝ)^exponent M
  let Q : ℝ := (2:ℝ)^exponent M
  let Ct := NLAPolynomialProductTreeRuntime.levelConstant M
  let Cr := NLAPolynomialRemainderRuntime.levelConstant M
  let Cd := divisionConstant M
  have hS : 0 < S := by dsimp [S];omega
  have hU : 0 < U := by dsimp only [U];positivity
  have hL : 0 < L := pow_pos (by decide) _
  have hLCount : L ≤ 2*m+2 := by
    have h := NLAPolynomialMultipoint.paddedCount_upper m
    change L < 2*max 1 m at h
    have hMax : max 1 m ≤ m+1 := by omega
    omega
  have hCap : L ≤ 2*S := by
    have h := NLAPolynomialMultipoint.paddedCount_upper m
    change L < 2*max 1 m at h
    have hMax : max 1 m ≤ S := by dsimp [S];omega
    omega
  have hUS : U ≤ 2*S := by dsimp only [U,S];omega
  have hKJ : (K:ℝ) ≤ J := by
    dsimp only [K,J]
    exact_mod_cast Nat.clog_mono_right 2 (by dsimp [S];omega : m ≤ S)
  have hJ : 0 ≤ J := Nat.cast_nonneg _
  have hF : 1 ≤ F := by dsimp [F];linarith
  have hV : 1 ≤ V := Real.one_le_rpow (by exact_mod_cast hS : (1:ℝ) ≤ S)
    ((by norm_num : (0:ℝ) ≤ 1).trans (exponent_ge_one M))
  have hQ : 1 ≤ Q := Real.one_le_rpow (by norm_num) ((by norm_num : (0:ℝ) ≤ 1).trans (exponent_ge_one M))
  have hSV : (S:ℝ) ≤ V := natural_le_power M S (by omega)
  have hLReal : (L:ℝ) ≤ 2*V := by
    have h : (L:ℝ) ≤ 2*(S:ℝ) := by exact_mod_cast hCap
    linarith
  have hPower (T : ℕ) (hT : T ≤ 2*S) : (T:ℝ)^exponent M ≤ Q*V := by
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ T)
      (by exact_mod_cast hT : (T:ℝ) ≤ 2*(S:ℝ))
      ((by norm_num : (0:ℝ) ≤ 1).trans (exponent_ge_one M))
    simpa only [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : (0:ℝ) ≤ S)] using h
  have hLPower := hPower L hCap
  have hUPower := hPower U hUS
  have hPowS : S ≤ 2^Nat.clog 2 S := Nat.le_pow_clog (by decide) S
  have hPowU : U ≤ 2^(Nat.clog 2 S+1) := by rw [pow_succ];omega
  have hLogU : Nat.clog 2 U ≤ Nat.clog 2 S+1 := Nat.clog_le_of_le_pow hPowU
  have hLogReal : (Nat.clog 2 U:ℝ)+1 ≤ J+2 := by dsimp only [J];exact_mod_cast (by omega : Nat.clog 2 U+1 ≤ Nat.clog 2 S+2)
  have hCt : 0 ≤ Ct := by dsimp [Ct,NLAPolynomialProductTreeRuntime.levelConstant];have h := multiplicationConstant_positive M;positivity
  have hCr : 0 ≤ Cr := by dsimp [Cr,NLAPolynomialRemainderRuntime.levelConstant];have h := NLAPolynomialRemainderRuntime.pairConstant_positive M;positivity
  have hCd : 0 ≤ Cd := (divisionConstant_positive M).le
  have hK : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hF2 : 0 ≤ F^2 := sq_nonneg _
  have hKSmall : (K:ℝ) ≤ F^2 := by dsimp only [F];nlinarith only [hKJ,hJ,sq_nonneg J]
  have hKProduct : (K:ℝ)*((K:ℝ)+3) ≤ F^2 := by
    have hFirst : (K:ℝ) ≤ F := by dsimp [F];linarith
    have hSecond : (K:ℝ)+3 ≤ F := by dsimp [F];linarith
    simpa only [pow_two] using mul_le_mul hFirst hSecond (by positivity : (0:ℝ) ≤ (K:ℝ)+3) (by linarith : 0 ≤ F)
  have hJSmall : J+2 ≤ F^2 := by dsimp only [F];nlinarith only [hJ,sq_nonneg J]
  have hTreeMain : (K:ℝ)*Ct*(L:ℝ)^exponent M ≤ Ct*F^2*Q*V := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_right hKSmall hCt) hLPower (by positivity) (mul_nonneg hF2 hCt)
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  have hRemMain : Cr*(K:ℝ)*((K:ℝ)+3)*(L:ℝ)^exponent M ≤ Cr*F^2*Q*V := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hKProduct hCr) hLPower (by positivity) (mul_nonneg hCr hF2)
    nlinarith only [h]
  have hDiv := uniformDivisionClock_le M U hM hU
  have hDivMain : (NLAPolynomialRemainderUniformClock.uniformDivisionClock (2^M) U:ℝ) ≤ Cd*F^2*Q*V := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left (hLogReal.trans hJSmall) hCd) hUPower
      (by positivity) (mul_nonneg hCd hF2)
    exact hDiv.trans (by simpa only [Cd,mul_assoc] using h)
  have hLinear : 7*(K:ℝ)+46*(L:ℝ)+141 ≤ 240*F^2*Q*V := by
    have hJScale := mul_le_mul_of_nonneg_left hV (show 0 ≤ 7*J by positivity)
    have hCoeff : 7*J+233 ≤ 240*F^2 := by dsimp only [F];nlinarith only [hJ,sq_nonneg J]
    have hCoeffScale := mul_le_mul_of_nonneg_right hCoeff (show 0 ≤ V by linarith)
    have hQScale := mul_le_mul_of_nonneg_right hQ (show 0 ≤ 240*F^2*V by positivity)
    nlinarith only [hKJ,hLReal,hV,hJScale,hCoeffScale,hQScale]
  have hTree := NLAPolynomialProductTreeRuntime.product_tree_bound M m hM
  have hRem := NLAPolynomialRemainderRuntime.remainder_loop_bound M K K 0 hM (by omega)
  have hLcast : (L:ℝ) = (2:ℝ)^K := by dsimp only [L];norm_cast
  rw [←hLcast] at hRem
  change (NLAPolynomialProductTreeRootExecution.treeClock (2^M) m:ℝ) ≤
    3*(K:ℝ)+27*((2:ℝ)^K)+43+(K:ℝ)*(Ct*((2:ℝ)^K)^exponent M+2) at hTree
  rw [←hLcast] at hTree
  change (NLAPolynomialMultipointExecution.multipointClock (2^M) N m:ℝ) ≤
    ((Ct+Cr+Cd+240)*Q)*F^2*V
  simp only [NLAPolynomialMultipointExecution.multipointClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  change (NLAPolynomialProductTreeRootExecution.treeClock (2^M) m:ℝ)+
    (NLAPolynomialRemainderUniformClock.uniformDivisionClock (2^M) U:ℝ)+19*(L:ℝ)+97+
    (NLAPolynomialMultipointLoop.loopClock (2^M) K 0 K:ℝ) ≤ _
  nlinarith only [hTree,hRem,hTreeMain,hRemMain,hDivMain,hLinear]

theorem clockConstant_positive (M : ℕ) : 0 < clockConstant M := by
  have hMul := multiplicationConstant_positive M
  have hPair := NLAPolynomialRemainderRuntime.pairConstant_positive M
  have hDiv := divisionConstant_positive M
  unfold clockConstant NLAPolynomialProductTreeRuntime.levelConstant NLAPolynomialRemainderRuntime.levelConstant
  positivity

theorem multipointProgram_in_caller_cost (before after : DeterministicSpectralRegularisation.Program)
    (stop : DeterministicSpectralRegularisation.Instruction) (M N m psrc source B : ℕ) (hM : 0 < M)
    (p : Polynomial ℂ) (points : ℕ → ℂ) (hp : p.degree < (N : WithBot ℕ))
    (hPBefore : psrc+2*N ≤ B) (hBefore : source+2*m ≤ B)
    (s : DeterministicSpectralRegularisation.MachineState) (hpc : s.pc = before.length)
    (hN : s.indices 0 = N) (hm : s.indices 1 = m) (hP : s.indices 15 = psrc)
    (hSource : s.indices 16 = source) (hB : s.indices 17 = B)
    (hPWords : ∀ i < N, NLAPolynomialDegree.readComplex s.memory psrc i = p.coeff i)
    (hWords : ∀ i < m, NLAPolynomialDegree.readComplex s.memory source i = points i) :
    ∃ steps final,
      DeterministicSpectralRegularisation.execute
        (DeterministicSpectralRegularisation.embedProgram before
          (NLAPolynomialMultipointProgram.rootProgram (2^M)) after stop) steps s = some final ∧
      (DeterministicSpectralRegularisation.embedProgram before
        (NLAPolynomialMultipointProgram.rootProgram (2^M)) after stop)[final.pc]? = some stop ∧
      (steps:ℝ) ≤ clockConstant M*((Nat.clog 2 (N+m+2):ℝ)+4)^2*(N+m+2:ℕ)^exponent M ∧
      m ≤ final.indices 2605 ∧
      (∀ i < m, NLAPolynomialDegree.readComplex final.memory (final.indices 2636) i = p.eval (points i)) ∧
      (∀ i < N, NLAPolynomialDegree.readComplex final.memory psrc i = p.coeff i) ∧
      (∀ i < m, NLAPolynomialDegree.readComplex final.memory source i = points i) ∧
      (∀ x, x < B ∨ NLAPolynomialMultipointLayout.workspaceEnd (2^M)
        (NLAPolynomialMultipointLayout.workspace
          (NLAPolynomialMultipointLayout.treeEnd B (67*(2^M)+4) (Nat.clog 2 m))
          (2^Nat.clog 2 m) (Nat.clog 2 m)) N (2^Nat.clog 2 m) ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 2700 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  have hk : 2 ≤ (2:ℕ)^M := by
    have h := Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ M by omega)
    simpa only [pow_one] using h
  obtain ⟨t,final,he,hStop,hPc,ht,hCount,hL,hK,hNodes,hWidth,hOutput,hValues,hCoeffs,hPoints,hmemory,hindices,hregisters⟩ :=
    NLAPolynomialMultipoint.multipointProgram_in_caller before after stop (2^M) N m psrc source B hk p points
      hp hPBefore hBefore s hpc hN hm hP hSource hB hPWords hWords
  have hClock := multipointClock_bound M N m hM
  exact ⟨t,final,he,hStop,(by exact_mod_cast ht : (t:ℝ) ≤
    NLAPolynomialMultipointExecution.multipointClock (2^M) N m).trans hClock,
    hCount,hValues,hCoeffs,hPoints,hmemory,hindices,hregisters⟩

end NLAPolynomialMultipointRuntime
