module

public import SpectralRegularisation.Implementation.RootSeedPrefixPropertiesWork
public import SpectralRegularisation.Implementation.VectorNormalizationRootWork

@[expose] public section

/-! Proposed source-first boundary for the manuscript's column normalization.
The following definitions are the source-first boundary independently
reviewed by Root before implementation. Execution is proved separately.

The implementation will reuse the already checked strided normalization56
kernel (79*n+106 ticks, positive returned scale, norm in [8/9,1]), ordinary
transpose/gather/scaling kernels and one fixed all-column loop. It will divide
right column j by the returned positive scale and multiply dual row j by
that same scale. Input eigenvectors are never orthogonalized.

Scratch Nat103000..104999; new outputs91088..91091. Existing X91084,Y91085,
B91086, diagonal values91081 and original seed parameters are preserved.
Space is four fresh n-by-n complex buffers plus n real-as-complex factors.
Only the two physical inverse identities are mathematical input premises;
nonzero columns and every guarded divisor must be derived internally. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalization
open DeterministicSpectralRegularisation Matrix NLAPolynomialDegree
  NLAMatrixMemoryRefinement NLARootSeedPhysicalGramVector

def sourceX (initial : MachineState) : Matrix (Fin (initial.indices 0)) (Fin (initial.indices 0)) ℂ :=
  readMatrix initial.memory (initial.indices 91084) (initial.indices 0)

def sourceY (initial : MachineState) : Matrix (Fin (initial.indices 0)) (Fin (initial.indices 0)) ℂ :=
  readMatrix initial.memory (initial.indices 91085) (initial.indices 0)

def outputX (initial final : MachineState) : Matrix (Fin (initial.indices 0)) (Fin (initial.indices 0)) ℂ :=
  readMatrix final.memory (final.indices 91088) (initial.indices 0)

def outputY (initial final : MachineState) : Matrix (Fin (initial.indices 0)) (Fin (initial.indices 0)) ℂ :=
  readMatrix final.memory (final.indices 91089) (initial.indices 0)

def factor (final : MachineState) (j : ℕ) : ℝ :=
  final.memory (final.indices 91090+2*j)

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  x_pointer : final.indices 91088=initial.indices 31+6*(initial.indices 0*initial.indices 0)
  y_pointer : final.indices 91089=initial.indices 31+4*(initial.indices 0*initial.indices 0)
  factors_pointer : final.indices 91090=initial.indices 31+8*(initial.indices 0*initial.indices 0)
  end_pointer : final.indices 91091=initial.indices 31+8*(initial.indices 0*initial.indices 0)+2*initial.indices 0
  frontier : final.indices 31=final.indices 91091
  bits : final.indices 4500=initial.indices 4500
  metadata : ∀ i,15 ≤ i → i ≤ 35 → i ≠ 31 → final.indices i=initial.indices i
  high_indices : ∀ i,90000 ≤ i → (i < 103000 ∨ 105000 ≤ i) →
    i ≠ 91088 → i ≠ 91089 → i ≠ 91090 → i ≠ 91091 → final.indices i=initial.indices i
  reals : ∀ i,79 ≤ i → final.registers i=initial.registers i
  memory : ∀ a,a < initial.indices 31 ∨ final.indices 31 ≤ a → final.memory a=initial.memory a
  factor_positive : ∀ j : Fin (initial.indices 0),0 < factor final j
  factor_imaginary_zero : ∀ j : Fin (initial.indices 0),final.memory (final.indices 91090+2*j+1)=0
  right_words : ∀ i j : Fin (initial.indices 0),
    outputX initial final i j=sourceX initial i j/((factor final j:ℝ):ℂ)
  dual_words : ∀ i j : Fin (initial.indices 0),
    outputY initial final i j=((factor final i:ℝ):ℂ)*sourceY initial i j
  column_window : ∀ j : Fin (initial.indices 0),
    (8/9:ℝ) ≤ ‖matrixColumn (initial.indices 0) (final.indices 91088) final.memory j‖ ∧
    ‖matrixColumn (initial.indices 0) (final.indices 91088) final.memory j‖ ≤ 1
  inverse_left : outputY initial final*outputX initial final=1
  inverse_right : outputX initial final*outputY initial final=1

end NLARootSeedColumnNormalization
end
