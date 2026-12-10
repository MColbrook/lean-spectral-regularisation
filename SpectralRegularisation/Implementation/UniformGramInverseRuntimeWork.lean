module

public import SpectralRegularisation.Implementation.UniformGramInverseRootWork

@[expose] public section

noncomputable section
namespace NLAUniformGramInverseRuntime
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLAUniformGramInverseRootProgram NLAUniformGramInverseRootSetup NLAUniformGramInverseRoot
open NLAMatrixMemoryRefinement NLAFastGramInverseRuntime

theorem rootProgram_in_caller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (before after : Program) (stop : Instruction) (n a out : ℕ) (s : MachineState)
    (hpc : s.pc = before.length) (hN : s.indices 1300 = n) (hA : s.indices 1301 = a)
    (hOut : s.indices 1302 = out) (hUnit : IsUnit (readMatrix s.memory a n)) :
    ∃ ticks final, execute (embedProgram before (rootProgram scheme) after stop) ticks s = some final ∧
      (embedProgram before (rootProgram scheme) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+programSize (rootSources scheme) ∧ ticks ≤ rootClock q R n ∧
      readMatrix final.memory out n*readMatrix s.memory a n = 1 ∧
      readMatrix s.memory a n*readMatrix final.memory out n = 1 ∧
      (∀ x, (x < out ∨ out+2*n*n ≤ x) → (x < freshBase n a out ∨ workspaceEnd q R n a out ≤ x) →
        final.memory x = s.memory x) ∧
      (∀ i, 1300 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨ticks,result,he,hh,hp,ht,hLeft,hRight,hm,hi,hr⟩ := rootProgram_correct scheme hq n a out source rfl hN hA hOut hUnit
  have hStart : relocateState before.length source = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before (rootProgram scheme) after stop ticks source result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before (rootProgram scheme) after stop result hh,
    congrArg (before.length+·) hp,ht,hLeft,hRight,hm,hi,hr⟩

theorem rootClock_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ ω, 2 < ω ∧ ω < p ∧ ∃ D > 0, ∀ n,
      (rootClock q R n:ℝ) ≤ D*((max 1 n:ℕ):ℝ)^ω := by
  obtain ⟨ω,hTwo,hω,C,hC,hMatrix⟩ := exists_matrix_clock_exponent q R p hq hRank hGap
  obtain ⟨K,hK,hInverse⟩ := inverseClock_real_bound q R 2000 ω C hTwo hC hMatrix
  refine ⟨ω,hTwo,hω,(K+2*C+1000)*(2:ℝ)^ω,by positivity,?_⟩
  intro n
  let level := Nat.clog 2 n
  let N := 2^level
  have hN : 1 ≤ N := Nat.one_le_pow _ _ (by decide)
  have hNReal : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hPowOne : (1:ℝ) ≤ (N:ℝ)^ω := Real.one_le_rpow hNReal (by linarith)
  have hSquare : (N:ℝ)*(N:ℝ) ≤ (N:ℝ)^ω := by
    have h := Real.rpow_le_rpow_of_exponent_le hNReal (by linarith : (2:ℝ) ≤ ω)
    simpa only [Real.rpow_two,pow_two] using h
  have hInvBound : (inverseClock q R 2000 level:ℝ) ≤ K*(N:ℝ)^ω := by
    simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using hInverse level
  have hMatrixBound : (NLAUniformMatrixRoot.rootClock q R N:ℝ) ≤ C*(N:ℝ)^ω := by
    simpa only [Nat.max_eq_right hN] using hMatrix N
  have hBound : (rootClock q R n:ℝ) ≤ (K+2*C+1000)*(N:ℝ)^ω := by
    change ((inverseClock q R 2000 level+2*NLAUniformMatrixRoot.rootClock q R N+500*(N*N+1):ℕ):ℝ) ≤ _
    push_cast
    nlinarith only [hInvBound,hMatrixBound,hSquare,hPowOne]
  have hCapNat := (NLAFixedRankMatrixRecursion.paddedOrder_lt 2 n (by decide)).le
  have hCap : (N:ℝ) ≤ 2*((max 1 n:ℕ):ℝ) := by
    exact_mod_cast hCapNat
  have hPower := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ N) hCap (by linarith : 0 ≤ ω)
  calc
    (rootClock q R n:ℝ) ≤ (K+2*C+1000)*(N:ℝ)^ω := hBound
    _ ≤ (K+2*C+1000)*(2*((max 1 n:ℕ):ℝ))^ω := mul_le_mul_of_nonneg_left hPower (by positivity)
    _ = ((K+2*C+1000)*(2:ℝ)^ω)*((max 1 n:ℕ):ℝ)^ω := by
      rw [Real.mul_rpow (by positivity : (0:ℝ) ≤ 2) (by positivity : (0:ℝ) ≤ (max 1 n:ℕ))]
      ring

end NLAUniformGramInverseRuntime
