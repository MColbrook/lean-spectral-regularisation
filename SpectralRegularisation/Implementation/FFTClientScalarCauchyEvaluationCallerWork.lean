module

/- Attributed higher-client port of ScalarCauchyEvaluationCallerWork; original guarded
source SHA256 9743781f896eebf2e6a7ea550698099462d0b4b65190fee428518250f8648b89. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyEvaluationRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyEvaluationCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientScalarCauchyEvaluationProgram NLAFFTClientScalarCauchyEvaluationData NLAFFTClientScalarCauchyEvaluationRoot

theorem rootProgram_in_caller (before after : Program) (stop : Instruction)
    (k m pointsBase leftBase rightBase B : ℕ) (hk : 32 ≤ k)
    (points a b : ℕ→ℂ) (hNorm : ∀ i<m,‖points i‖≤2) (s : MachineState) (hp : s.pc=before.length)
    (hInput : NLAFFTClientScalarCauchyNumeratorSetup.Inputs m pointsBase leftBase rightBase B s)
    (hPointsBefore : pointsBase+2*m≤B) (hLeftBefore : leftBase+2*m≤B)
    (hRightBefore : rightBase+2*m≤B)
    (hPoints : ∀ i<m,readComplex s.memory pointsBase i=points i)
    (hLeft : ∀ i<m,readComplex s.memory leftBase i=a i)
    (hRight : ∀ i<m,readComplex s.memory rightBase i=b i) :
    ∃ ticks f,execute (embedProgram before (rootProgram k) after stop) ticks s=some f ∧
      (embedProgram before (rootProgram k) after stop)[f.pc]?=some stop ∧
      f.pc=before.length+address k 11 ∧ ticks≤clock k m ∧
      f.indices 0=samples m ∧ f.indices 16=outputBase k m B ∧ f.indices 17=finalEnd k m B ∧
      f.indices 42319=NLAFFTClientScalarCauchyEvaluationMetadata.denominatorValuesBase k m B ∧
      B≤outputBase k m B ∧
      (∀ j<samples m,readComplex f.memory (outputBase k m B) j=
        NLAScalarCauchyNumeratorAlgebra.cauchySum m points a b (NLAScalarCauchyExternalNodes.point (samples m) j)) ∧
      (∀ j<samples m,readComplex f.memory (NLAFFTClientScalarCauchyEvaluationMetadata.denominatorValuesBase k m B) j=
        (NLAPolynomialInterpolationAlgebra.pointProduct m points).eval (NLAScalarCauchyExternalNodes.point (samples m) j)) ∧
      (∀ x : ℕ,x<B ∨ finalEnd k m B≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,42400 ≤ i → f.indices i=s.indices i) ∧
      (∀ i : ℕ,32 ≤ i → f.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  have hI : NLAFFTClientScalarCauchyNumeratorSetup.Inputs m pointsBase leftBase rightBase B initial :=
    ⟨hInput.count,hInput.nodes,hInput.left,hInput.right,hInput.arena⟩
  obtain ⟨ticks,u,he,hh,hpc,ht,hCount,hOut,hFront,hDenOut,hStart,hValues,hDenValues,hm,hi,hr⟩:=
    rootProgram_correct k m pointsBase leftBase rightBase B hk points a b hNorm initial rfl hI
      hPointsBefore hLeftBefore hRightBefore hPoints hLeft hRight
  have hInitial : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  refine ⟨ticks,relocateState before.length u,?_,?_,?_,ht,hCount,hOut,hFront,hDenOut,hStart,hValues,hDenValues,hm,hi,hr⟩
  · simpa only [hInitial] using embedProgram_execute before (rootProgram k) after stop ticks initial u he
  · exact embedProgram_halt_target before (rootProgram k) after stop u hh
  · change before.length+u.pc=before.length+address k 11
    rw [hpc]

end NLAFFTClientScalarCauchyEvaluationCaller
