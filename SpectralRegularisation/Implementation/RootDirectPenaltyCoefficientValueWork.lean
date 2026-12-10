module

public import SpectralRegularisation.Implementation.RootDirectPenaltyCoefficientStateWork

@[expose] public section

/-! Complex meanings of the actual real/imaginary snapshot arithmetic.
E alone is conjugated; the caller's row is multiplied without conjugation. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDirectPenaltyCoefficient
open DeterministicSpectralRegularisation NLAPolynomialDegree

theorem word_offset (memory : ℕ → ℝ) (base j : ℕ) :
    readComplex memory (base+2*j) 0=readComplex memory base j := by
  simp [readComplex]

theorem row_started_column (s : MachineState) : columnValue (rowStarted s)=
    readComplex s.memory (s.indices 118021) 0 := by
  simp [columnValue,rowStarted,snapshot,updates,readComplex]

theorem row_started_inner (s : MachineState) : innerValue (rowStarted s)=0 := by
  apply Complex.ext <;> simp [innerValue,rowStarted,snapshot,updates]

theorem row_started_outer (s : MachineState) : outerValue (rowStarted s)=outerValue s := by
  simp [outerValue,rowStarted,snapshot,updates]

theorem inner_next_value (s : MachineState) : innerValue (innerNext s)=innerValue s+
    star (readComplex s.memory (s.indices 118020) 0)*
      readComplex s.memory (s.indices 118022) 0 := by
  apply Complex.ext <;>
    simp [innerValue,innerNext,innerArithmetic,innerRead,snapshot,updates,readComplex,
      Complex.mul_re,Complex.mul_im,Complex.star_def] <;> ring

theorem inner_next_column (s : MachineState) : columnValue (innerNext s)=columnValue s := by
  simp [columnValue,innerNext,innerArithmetic,innerRead,snapshot,updates]

theorem inner_next_outer (s : MachineState) : outerValue (innerNext s)=outerValue s := by
  simp [outerValue,innerNext,innerArithmetic,innerRead,snapshot,updates]

theorem row_next_value (s : MachineState) : outerValue (rowNext s)=
    outerValue s+columnValue s*innerValue s := by
  apply Complex.ext <;>
    simp [outerValue,columnValue,innerValue,rowNext,snapshot,updates,Complex.mul_re,Complex.mul_im]

theorem finished_output (s : MachineState) : output (finished s)=
    (s.registers 118006:ℂ)*outerValue s := by
  apply Complex.ext <;> simp [output,finished,snapshot,updates,outerValue,Complex.mul_re,Complex.mul_im]

end NLARootDirectPenaltyCoefficient
end
