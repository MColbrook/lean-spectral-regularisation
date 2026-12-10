module

/- Attributed higher-client port of ScalarCauchyNumeratorCallerWork; original guarded source
SHA256 606b8b29e17cff600d8c838d7aa0d8a919d726d83c8d717037b02ed6859872a1. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyNumeratorExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyNumeratorExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientScalarCauchyNumeratorProgram NLAFFTClientScalarCauchyNumeratorSetup NLAPolynomialProductTreeLayout

theorem rootProgram_in_caller (before after : Program) (stop : Instruction) (k m pointsBase leftBase rightBase B : ℕ) (hk : 32 ≤ k)
    (points a b : ℕ→ℂ) (s : MachineState) (hp : s.pc=before.length)
    (hInput : Inputs m pointsBase leftBase rightBase B s)
    (hPointsBefore : pointsBase+2*m≤B) (hLeftBefore : leftBase+2*m≤B)
    (hRightBefore : rightBase+2*m≤B)
    (hPoints : ∀ i<m,readComplex s.memory pointsBase i=points i)
    (hLeft : ∀ i<m,readComplex s.memory leftBase i=a i)
    (hRight : ∀ i<m,readComplex s.memory rightBase i=b i) :
    ∃ ticks f,execute (embedProgram before (rootProgram k) after stop) ticks s=some f ∧
      (embedProgram before (rootProgram k) after stop)[f.pc]?=some stop ∧
      f.pc=before.length+address k 4 ∧ ticks≤26*m+NLAFFTClientPolynomialWeightedTreeExecution.treeClock k m+25 ∧
      f.indices 3114=2^Nat.clog 2 m+1 ∧
      f.indices 3115=levelBase (treeBase m B) (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m) ∧
      f.indices 3120=endAddress k m B ∧
      (∀ i<f.indices 3114,readComplex f.memory (f.indices 3116) i=
        (NLAScalarCauchyNumeratorAlgebra.numerator m points a b).coeff i) ∧
      (∀ i<2^Nat.clog 2 m+1,readComplex f.memory
        (levelBase (treeBase m B) (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m)) i=
        (NLAPolynomialInterpolationAlgebra.pointProduct m points).coeff i) ∧
      (∀ x : ℕ,x<B ∨ endAddress k m B≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,42110 ≤ i → f.indices i=s.indices i) ∧
      (∀ i : ℕ,32 ≤ i → f.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  have hInput0 : Inputs m pointsBase leftBase rightBase B initial :=
    ⟨hInput.count,hInput.nodes,hInput.left,hInput.right,hInput.arena⟩
  obtain ⟨ticks,f,he,hh,hpf,rest⟩:=rootProgram_correct k m pointsBase leftBase rightBase B hk
    points a b initial rfl hInput0 hPointsBefore hLeftBefore hRightBefore hPoints hLeft hRight
  have hstart : relocateState before.length initial=s := by
    cases s;simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length f,?_,?_,?_,rest⟩
  · simpa only [hstart] using embedProgram_execute before (rootProgram k) after stop ticks initial f he
  · exact embedProgram_halt_target before (rootProgram k) after stop f hh
  · simp only [relocateState,hpf]

end NLAFFTClientScalarCauchyNumeratorExecution
