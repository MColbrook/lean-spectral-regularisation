module

/- Bounds the proved executed logarithm clock. The fixed radix precedes all
   runtime sizes; real powers and logarithms are analysis only. -/
public import SpectralRegularisation.Implementation.PolynomialLogExecutionWork
public import SpectralRegularisation.Implementation.PolynomialClientRuntimeWork

@[expose] public section

noncomputable section
namespace NLAPolynomialLogRuntime
open NLAPolynomialClientRuntime

def clockConstant (a : ℕ) : ℝ :=
  3*(multiplicationConstant a*(2:ℝ)^exponent a)+600

theorem logClock_bound (a M N : ℕ) (ha : 0<a) :
    (NLAPolynomialLogExecution.logClock (2^a) M N : ℝ) ≤
      clockConstant a*((Nat.clog 2 (M+N+2):ℝ)+1)*(M+N+2:ℕ)^exponent a := by
  let P := NLATruncatedReciprocalMachine.workCapacity M N
  let K := Nat.clog 2 (max M N)
  let S := M+N+2
  let J : ℝ := Nat.clog 2 S
  let V : ℝ := (S:ℝ)^exponent a
  let C := multiplicationConstant a
  let Q : ℝ := (2:ℝ)^exponent a
  let A := C*Q
  have hS : 0<S := by dsimp [S];omega
  have hP : 0<P := pow_pos (by decide) _
  have hJ : 0≤J := Nat.cast_nonneg _
  have hC : 0<C := multiplicationConstant_positive a
  have hQ : 0<Q := Real.rpow_pos_of_pos (by norm_num) _
  have hA : 0≤A := by dsimp [A];positivity
  have hV : 1≤V := Real.one_le_rpow (by exact_mod_cast hS : (1:ℝ)≤S)
    ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a))
  have hSV : (S:ℝ)≤V := natural_le_power a S (by omega)
  have hPSize : P≤2*S := by
    have h := NLAPolynomialMultipoint.paddedCount_upper (max M N)
    change P<2*max 1 (max M N) at h
    have hMax : max 1 (max M N)≤S := by dsimp [S];omega
    omega
  have hPReal : (P:ℝ)≤2*V := by
    have h : (P:ℝ)≤2*(S:ℝ) := by exact_mod_cast hPSize
    linarith only [h,hSV]
  have hNReal : (N:ℝ)≤V := (by exact_mod_cast (show N≤S by dsimp [S];omega) : (N:ℝ)≤S).trans hSV
  have hKJ : (K:ℝ)≤J := by
    dsimp only [K,J]
    exact_mod_cast Nat.clog_mono_right 2 (by dsimp [S];omega : max M N≤S)
  have hPower : (P:ℝ)^exponent a≤Q*V := by
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ)≤P)
      (by exact_mod_cast hPSize : (P:ℝ)≤2*(S:ℝ))
      ((by norm_num : (0:ℝ)≤1).trans (exponent_ge_one a))
    simpa only [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity : (0:ℝ)≤S)] using h
  have hRoot := NLAToomBackendRuntime.rootClock_le_real_power a P ha hP
  change (NLAToomRootExecution.rootClock (2^a) P:ℝ)≤C*(P:ℝ)^exponent a at hRoot
  have hT : (NLAToomRootExecution.rootClock (2^a) P:ℝ)≤A*V := by
    exact hRoot.trans (by simpa only [A,mul_assoc] using mul_le_mul_of_nonneg_left hPower hC.le)
  have hInside : 2*(NLAToomRootExecution.rootClock (2^a) P:ℝ)+48*(P:ℝ)+102≤(2*A+198)*V := by
    nlinarith only [hT,hPReal,hV]
  have hTail : (NLAToomRootExecution.rootClock (2^a) P:ℝ)+70*(P:ℝ)+14*(N:ℝ)+224≤(A+378)*V := by
    nlinarith only [hT,hPReal,hNReal,hV]
  have hMain := mul_le_mul hKJ hInside (by positivity) hJ
  have hThree := mul_le_mul_of_nonneg_left hV (show 0≤3*J by positivity)
  have hAll : (NLAPolynomialLogExecution.logClock (2^a) M N:ℝ)≤((2*A+201)*J+(A+378))*V := by
    simp only [NLAPolynomialLogExecution.logClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    change (K:ℝ)*(2*(NLAToomRootExecution.rootClock (2^a) P:ℝ)+48*(P:ℝ)+102)+
      (NLAToomRootExecution.rootClock (2^a) P:ℝ)+70*(P:ℝ)+14*(N:ℝ)+3*(K:ℝ)+224≤_
    nlinarith only [hMain,hTail,hThree,hKJ]
  have hCoeff : (2*A+201)*J+(A+378)≤(3*A+600)*(J+1) := by nlinarith only [hA,hJ,mul_nonneg hA hJ]
  exact hAll.trans (mul_le_mul_of_nonneg_right hCoeff (by linarith only [hV]))

theorem clockConstant_positive (a : ℕ) : 0<clockConstant a := by
  have h := multiplicationConstant_positive a
  dsimp [clockConstant]
  positivity

theorem rootProgram_in_caller_cost
    (before after : DeterministicSpectralRegularisation.Program) (stop : DeterministicSpectralRegularisation.Instruction)
    (a M N source output B : ℕ) (ha : 0<a) (hN : 0<N)
    (hSourceBefore : source+2*M≤B) (hOutputBefore : output+2*N≤B)
    (hSeparate : source+2*M≤output ∨ output+2*N≤source)
    (f : Polynomial ℂ) (hf : f.degree<(M:WithBot ℕ)) (hf0 : f.coeff 0=1)
    (s : DeterministicSpectralRegularisation.MachineState) (hpc : s.pc=before.length)
    (hM : s.indices 0=M) (hTarget : s.indices 1=N) (hSource : s.indices 15=source)
    (hOutput : s.indices 16=output) (hB : s.indices 17=B)
    (hWords : ∀ i<M, NLAPolynomialDegree.readComplex s.memory source i=f.coeff i) :
    let P := NLATruncatedReciprocalMachine.workCapacity M N
    ∃ ticks final,
      DeterministicSpectralRegularisation.execute
        (DeterministicSpectralRegularisation.embedProgram before (NLAPolynomialLogProgram.rootProgram (2^a)) after stop)
        ticks s=some final ∧
      (DeterministicSpectralRegularisation.embedProgram before (NLAPolynomialLogProgram.rootProgram (2^a)) after stop)[final.pc]?=some stop ∧
      (ticks:ℝ) ≤ clockConstant a*((Nat.clog 2 (M+N+2):ℝ)+1)*(M+N+2:ℕ)^exponent a ∧
      final.indices 0=N ∧ final.indices 16=output ∧ final.indices 4510=P ∧
      M≤P ∧ N≤P ∧ 0<P ∧ P<2*max 1 (max M N) ∧
      (∀ i<N, NLAPolynomialDegree.readComplex final.memory output i=
        (PowerSeries.trunc N (PowerSeries.logOf (f : PowerSeries ℂ))).coeff i) ∧
      (∀ i<M, NLAPolynomialDegree.readComplex final.memory source i=f.coeff i) ∧
      (∀ z, (z<output ∨ output+2*N≤z) → (z<B ∨ NLAPolynomialLogLayout.workspaceEnd (2^a) P B≤z) → final.memory z=s.memory z) ∧
      (∀ r, 4530≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  have hRadix : 2≤2^a := by
    have h := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 1≤a by omega)
    simpa only [pow_one] using h
  obtain ⟨ticks,final,he,hStop,hp,ht,hCount,hOut,hCapacity,hMP,hNP,hPositive,hUpper,hw,hInput,hm,hi,hr⟩ :=
    NLAPolynomialLogExecution.rootProgram_in_caller before after stop (2^a) M N source output B hRadix hN
      hSourceBefore hOutputBefore hSeparate f hf hf0 s hpc hM hTarget hSource hOutput hB hWords
  have hBound : (ticks:ℝ) ≤ clockConstant a*((Nat.clog 2 (M+N+2):ℝ)+1)*(M+N+2:ℕ)^exponent a :=
    (by exact_mod_cast ht : (ticks:ℝ)≤NLAPolynomialLogExecution.logClock (2^a) M N).trans (logClock_bound a M N ha)
  exact ⟨ticks,final,he,hStop,hBound,hCount,hOut,hCapacity,hMP,hNP,hPositive,hUpper,hw,hInput,hm,hi,hr⟩

end NLAPolynomialLogRuntime
