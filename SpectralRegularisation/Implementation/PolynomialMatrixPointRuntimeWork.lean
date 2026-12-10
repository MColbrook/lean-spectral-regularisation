module

public import SpectralRegularisation.Implementation.PolynomialMatrixPointExecutionWork
public import SpectralRegularisation.Implementation.FastRationalSchemeWork

@[expose] public section

/-! The finite rational scheme, exponent, constant and code are chosen
before every runtime order/point count/table. Upstream rational-rank proofs
and the checked square backend are reused with zero new dependency credit. -/
noncomputable section
namespace NLAPolynomialMatrixPointRuntime
open Matrix DeterministicSpectralRegularisation
open NLAPolynomialMatrixPointProgram NLAPolynomialMatrixPointLayout NLAPolynomialMatrixPointExecution

theorem rank_exponent_gt_two (q R : ℕ) (ω : ℝ) (hq : 2 ≤ q) (hRank : q*q ≤ R)
    (hGap : (R:ℝ)<(q:ℝ)^ω) : 2<ω := by
  by_contra h
  have hω : ω ≤ 2 := by linarith
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hPower := Real.rpow_le_rpow_of_exponent_le hq1 hω
  norm_num only [Real.rpow_two] at hPower
  have hr : (q:ℝ)*(q:ℝ) ≤ R := by exact_mod_cast hRank
  nlinarith

theorem point_clock_bound (q R : ℕ) (p : ℝ) (hq : 2 ≤ q) (hRank : q*q ≤ R)
    (hGap : (R:ℝ)<(q:ℝ)^p) (hp : 2<p) :
    ∃ ω C : ℝ, 2<ω ∧ ω<p ∧ 0<C ∧ ∀ k m : ℕ,
      ((m*(NLAUniformMatrixRoot.rootClock q R k+22*(k*k)+39)+21 : ℕ) : ℝ) ≤
        C*(m+1 : ℝ)*(max 1 k : ℕ)^ω := by
  obtain ⟨ω,hω,hωp,hGapω⟩ := NLAUniformMatrixRoot.exists_positive_rank_exponent q R p hq hRank hGap
  have hω2 := rank_exponent_gt_two q R ω hq hRank hGapω
  obtain ⟨C,hC,hRoot⟩ := NLAUniformMatrixRoot.rootClock_exponent_bound q R ω hq hRank hGapω
  refine ⟨ω,C+82,hω2,hωp,by linarith,?_⟩
  intro k m
  let K : ℝ := ((max 1 k : ℕ):ℝ)
  let V : ℝ := K^ω
  have hK1 : 1 ≤ K := by dsimp only [K];exact_mod_cast (le_max_left 1 k)
  have hk : (k:ℝ) ≤ K := by dsimp only [K];exact_mod_cast (le_max_right 1 k)
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hV1 : 1 ≤ V := Real.one_le_rpow hK1 (by linarith)
  have hSquare : (k:ℝ)*(k:ℝ) ≤ V := by
    have hP := Real.rpow_le_rpow_of_exponent_le hK1 (le_of_lt hω2)
    norm_num only [Real.rpow_two] at hP
    change K^2 ≤ V at hP
    nlinarith
  have hRootBound : (NLAUniformMatrixRoot.rootClock q R k : ℝ) ≤ C*V := by
    simpa only [V,K] using hRoot k
  have hRound : ((NLAUniformMatrixRoot.rootClock q R k+22*(k*k)+39 : ℕ):ℝ) ≤ (C+61)*V := by
    push_cast
    nlinarith
  have hExtra : 0 ≤ (21*(m:ℝ)+C+61)*V := by positivity
  calc
    _ = (m:ℝ)*((NLAUniformMatrixRoot.rootClock q R k+22*(k*k)+39 : ℕ):ℝ)+21 := by push_cast;ring
    _ ≤ (m:ℝ)*((C+61)*V)+21*V := by
      exact add_le_add (mul_le_mul_of_nonneg_left hRound hm0) (by nlinarith)
    _ ≤ (C+82)*(m+1 : ℝ)*V := by nlinarith

/-- Unconditional finite code and strict exponent, using the pinned
external rational scheme. All runtime tables remain ordinary memory. -/
theorem exists_fixed_point_product_program :
    ∃ (q R : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (ω C : ℝ),
      2 ≤ q ∧ q*q ≤ R ∧ 2<ω ∧ ω<(119/50:ℝ) ∧ 0<C ∧
      (pointProgram scheme).length=(NLAUniformMatrixRoot.rootProgram scheme).length+79 ∧
      ∀ (before after : Program) (stop : Instruction) (k m a b output : ℕ) (s : MachineState),
      s.pc=before.length → s.indices 0=k → s.indices 1=m →
      s.indices 15=a → s.indices 16=b → s.indices 17=output →
      valuesEnd a k m ≤ output → valuesEnd b k m ≤ output →
      ∃ ticks u, execute (embedProgram before (pointProgram scheme) after stop) ticks s=some u ∧
        (embedProgram before (pointProgram scheme) after stop)[u.pc]?=some stop ∧
        (ticks:ℝ) ≤ C*(m+1 : ℝ)*(max 1 k : ℕ)^ω ∧
        (∀ t<m, NLAMatrixMemoryRefinement.readMatrix u.memory (pointBase output k t) k=
          pointMatrix s.memory a k m t*pointMatrix s.memory b k m t) ∧
        (∀ z, (z<output ∨ valuesEnd output k m ≤ z) →
          (z<temporaryA output k m ∨ endAddress q R output k m ≤ z) → u.memory z=s.memory z) ∧
        (∀ i, 9540 ≤ i → u.indices i=s.indices i) ∧
        (∀ i, 32 ≤ i → u.registers i=s.registers i) := by
  obtain ⟨q,R,hq,hRank,hGap,hScheme⟩ := NLAFastRationalScheme.exists_fast_rational_scheme
  obtain ⟨scheme⟩ := hScheme
  have hRank' : q*q ≤ R := by simpa only [pow_two] using hRank
  obtain ⟨ω,C,hω,hωp,hC,hClock⟩ := point_clock_bound q R (119/50) hq hRank' hGap (by norm_num)
  refine ⟨q,R,scheme,ω,C,hq,hRank',hω,hωp,hC,pointProgram_length scheme,?_⟩
  intro before after stop k m a b output s hpc hk hm ha hb ho hA hB
  obtain ⟨ticks,u,he,hat,ht,hProducts,hMem,hIdx,hReals⟩ :=
    pointProgram_in_caller scheme hq before after stop k m a b output s hpc hk hm ha hb ho hA hB
  refine ⟨ticks,u,he,hat,?_,hProducts,hMem,hIdx,hReals⟩
  exact (show (ticks:ℝ) ≤ (m*(NLAUniformMatrixRoot.rootClock q R k+22*(k*k)+39)+21 : ℕ) by exact_mod_cast ht).trans
    (hClock k m)

end NLAPolynomialMatrixPointRuntime
