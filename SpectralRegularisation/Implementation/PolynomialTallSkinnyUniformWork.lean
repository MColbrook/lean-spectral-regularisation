module

public import SpectralRegularisation.Implementation.PolynomialTallSkinnyCodeWork
public import SpectralRegularisation.Implementation.PolynomialTallSkinnyRuntimeWork
public import SpectralRegularisation.Implementation.FastRationalSchemeWork

@[expose] public section

/-! The fixed external rational matrix scheme, finite code and constants
precede every runtime dimension, memory, arena and caller. This is a complete
rectangular polynomial product, with its separated fixed-Toom rate retained. -/
noncomputable section
namespace NLAPolynomialTallSkinnyUniform
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialTallSkinnyProgram NLAPolynomialTallSkinnyData
open NLAPolynomialTallSkinnyCorrectness NLAPolynomialTallSkinnyCorrectCaller
open NLAPolynomialTallSkinnyRuntime NLAPolynomialTallSkinnyInnerLoop
open NLAThinProductBlocking

theorem exists_fixed_tall_skinny_product (M : ℕ) (hM : 0<M) :
    ∃ (q R : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (code : Program) (ω C : ℝ),
      2 ≤ q ∧ q*q ≤ R ∧ code=tallSkinnyProgram (2^M) scheme ∧
      code.length=(NLAPolynomialMatrixCoefficientProgram.coefficientProgram (2^M) scheme).length+707 ∧
      2<ω ∧ ω<(119/50:ℝ) ∧ 0<C ∧
      ∀ (before after : Program) (stop : Instruction) (L : Layout) (s : MachineState),
      s.pc=before.length → Inputs L s → 0<L.order → L.cols ≤ L.order →
      L.keep ≤ 2*L.inputCount+1 →
      L.left+2*(L.rows*leftStride L+L.inner*L.inputCount+L.inputCount) ≤ L.arena →
      L.right+2*(L.inner*rightStride L+L.cols*L.inputCount+L.inputCount) ≤ L.arena →
      L.output+2*(L.rows*(L.cols*L.keep)+L.cols*L.keep+L.keep) ≤ L.arena →
      L.left+2*((L.rows*L.inner)*L.inputCount) ≤ L.output →
      L.right+2*((L.inner*L.cols)*L.inputCount) ≤ L.output →
      ∃ ticks t, execute (embedProgram before code after stop) ticks s=some t ∧
        (embedProgram before code after stop)[t.pc]?=some stop ∧
        t.pc=before.length+address (2^M) scheme 23 ∧
        (ticks:ℝ) ≤ C*((blockCount L.rows L.order+1)*(blockCount L.inner L.order+1):ℕ)*
          ((Nat.clog 2 (L.inputCount+2):ℝ)+8)^2*
          (((L.order*L.order+1:ℕ):ℝ)*(L.inputCount+2:ℕ)^NLAPolynomialClientRuntime.exponent M+
            (L.inputCount+2:ℕ)*(max 1 L.order:ℕ)^ω) ∧
        Updated L s.memory t.memory ∧
        t.indices 0=L.rows ∧ t.indices 1=L.cols ∧ t.indices 2=L.keep ∧
        t.indices 15=L.output ∧ t.indices 16=outputEnd L ∧
        (∀ z, (z<L.output ∨ outputEnd L ≤ z) →
          (z<L.arena ∨ arenaEnd (2^M) q R L ≤ z) → t.memory z=s.memory z) ∧
        (∀ i, 15200 ≤ i → t.indices i=s.indices i) ∧
        (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨q,R,hq,hRank,hGap,hScheme⟩:=NLAFastRationalScheme.exists_fast_rational_scheme
  obtain ⟨scheme⟩:=hScheme
  have hRank' : q*q ≤ R := by simpa only [pow_two] using hRank
  obtain ⟨ω,C,hω,hωp,hC,hClock⟩:=grid_clock_bound_separated M q R hM hq hRank' hGap
  have hK : 2 ≤ 2^M := by
    have h:=Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ M by omega)
    simpa only [pow_one] using h
  refine ⟨q,R,scheme,tallSkinnyProgram (2^M) scheme,ω,C,hq,hRank',rfl,
    NLAPolynomialTallSkinnyCode.tallSkinnyProgram_length (2^M) scheme,hω,hωp,hC,?_⟩
  intro before after stop L s hpc hi hw hCols hKeep hLeft hRight hBefore hLeftInput hRightInput
  obtain ⟨ticks,t,he,hAt,hPC,ht,hUpdated,h0,h1,h2,h15,h16,hm,hIdx,hReal⟩:=
    tallSkinnyProgram_in_caller before after stop (2^M) scheme hK hq L s hpc hi hw
      hCols hKeep hLeft hRight hBefore hLeftInput hRightInput
  refine ⟨ticks,t,he,hAt,hPC,?_,hUpdated,h0,h1,h2,h15,h16,hm,hIdx,hReal⟩
  exact (show (ticks:ℝ) ≤ NLAPolynomialTallSkinnyExecution.gridClock (2^M) q R L by exact_mod_cast ht).trans
    (hClock L hw hCols hKeep)

end NLAPolynomialTallSkinnyUniform

