module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationDataWork
public import SpectralRegularisation.Implementation.ComplexConstantFillWork

@[expose] public section

/-! Source-first boundary approved by Root before implementation. The actual
producer fills its own all-ones vector and calls reviewed Normalization56.
Two n-word complex buffers are honest live storage, not a supplied vector.
The single returned positive c is accessible at REAL106150. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedFlatVector
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAVectorProjectionEuclidean

def q (initial final : MachineState) : EuclideanSpace ℂ (Fin (initial.indices 0)) :=
  vector (initial.indices 0) 1 (final.indices 91092) final.memory

def gamma (initial final : MachineState) : ℝ := ‖q initial final‖^2

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  q_pointer : final.indices 91092=initial.indices 31+2*initial.indices 0
  end_pointer : final.indices 91093=initial.indices 31+4*initial.indices 0
  frontier : final.indices 31=final.indices 91093
  bits : final.indices 4500=initial.indices 4500
  metadata : ∀ i,15 ≤ i → i ≤ 35 → i ≠ 31 → final.indices i=initial.indices i
  high_indices : ∀ i,90000 ≤ i → (i < 104000 ∨ 105000 ≤ i) →
    i ≠ 91092 → i ≠ 91093 → final.indices i=initial.indices i
  reals : ∀ i,79 ≤ i → i ≠ 106150 → final.registers i=initial.registers i
  memory : ∀ a,a < initial.indices 31 ∨ final.indices 31 ≤ a → final.memory a=initial.memory a
  scale_positive : 0 < final.registers 106150
  words : ∀ j : Fin (initial.indices 0),
    readComplex final.memory (final.indices 91092) j=(1:ℂ)/((final.registers 106150:ℝ):ℂ)
  real_words : ∀ j : Fin (initial.indices 0),
    final.memory (final.indices 91092+2*j)=1/final.registers 106150
  imaginary_words : ∀ j : Fin (initial.indices 0),final.memory (final.indices 91092+2*j+1)=0
  norm_window : (8/9:ℝ) ≤ ‖q initial final‖ ∧ ‖q initial final‖ ≤ 1
  gram_formula : gamma initial final=(initial.indices 0:ℝ)/(final.registers 106150)^2
  gram_window : (1/4:ℝ) ≤ gamma initial final ∧ gamma initial final ≤ 1

end NLARootSeedFlatVector
end
