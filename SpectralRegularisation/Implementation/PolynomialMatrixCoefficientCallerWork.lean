module

public import SpectralRegularisation.Implementation.PolynomialMatrixCoefficientExecutionWork

@[expose] public section

noncomputable section
namespace NLAPolynomialMatrixCoefficientCaller
open DeterministicSpectralRegularisation
open NLAPolynomialMatrixCoefficientProgram NLAPolynomialMatrixCoefficientData
open NLAPolynomialMatrixCoefficientAlgebra NLAPolynomialMatrixCoefficientFrame
open NLAPolynomialMatrixCoefficientExecution
variable {q R : ℕ}

theorem coefficientProgram_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 2 ≤ K) (hq : 2 ≤ q)
    (k N a b B : ℕ) (A C : ℕ → ℕ → Polynomial ℂ)
    (hA : ∀ i<k, ∀ j<k, (A i j).degree<(N:WithBot ℕ))
    (hC : ∀ i<k, ∀ j<k, (C i j).degree<(N:WithBot ℕ))
    (hBeforeA : a+2*(k*k)*N ≤ B) (hBeforeC : b+2*(k*k)*N ≤ B)
    (s : MachineState) (hpc : s.pc=before.length) (hk : s.indices 0=k) (hN : s.indices 1=N)
    (ha : s.indices 15=a) (hb : s.indices 16=b) (hB : s.indices 17=B)
    (hCoeffsA : NLAPolynomialArrayEvaluationData.Coefficients s.memory a (k*k) N (flatPolynomial A k))
    (hCoeffsC : NLAPolynomialArrayEvaluationData.Coefficients s.memory b (k*k) N (flatPolynomial C k)) :
    ∃ ticks t, execute (embedProgram before (coefficientProgram K scheme) after stop) ticks s=some t ∧
      (embedProgram before (coefficientProgram K scheme) after stop)[t.pc]?=some stop ∧
      ticks ≤ coefficientClock K q R k N ∧
      t.indices 0=k ∧ t.indices 1=samples N ∧ t.indices 16=coefficientBase B k N ∧
      NLAPolynomialArrayInterpolationReconstruct.Coefficients t.memory (coefficientBase B k N) (k*k) (samples N)
        (flatPolynomial (productPolynomial A C k) k) ∧
      Frame B (endAddress K q R B k N) t.memory s.memory ∧
      (∀ i, 10080 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨ticks,t,he,hh,ht,hOrder,hCount,hOut,hCoeffs,hMem,hIdx,hReals⟩ :=
    coefficientProgram_correct K scheme hK hq k N a b B A C hA hC hBeforeA hBeforeC
      initial rfl hk hN ha hb hB hCoeffsA hCoeffsC
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length t,?_,?_,ht,hOrder,hCount,hOut,hCoeffs,hMem,hIdx,hReals⟩
  · simpa only [hStart] using embedProgram_execute before (coefficientProgram K scheme) after stop ticks initial t he
  · exact embedProgram_halt_target before (coefficientProgram K scheme) after stop t hh

end NLAPolynomialMatrixCoefficientCaller
