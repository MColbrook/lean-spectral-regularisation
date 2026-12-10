module

public import SpectralRegularisation.Implementation.StructuredGeneratorColumnProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredGeneratorColumnBounds
open NLAStructuredGeneratorColumnProgram NLARectangularConjugateTranspose

/-- Every written intermediate interval lies above the requested output and
below the explicitly computed finite allocation endpoint. -/
theorem layout_bounds (n N w source output : ℕ) (hN : n ≤ N) :
    source+2*n*w ≤ transposeCopy n N w source output ∧
    output+2*N*w ≤ transposeCopy n N w source output ∧
    transposeCopy n N w source output+2*n*w ≤ paddedCopy n N w source output ∧
    paddedCopy n N w source output+2*N*w ≤ finish n N w source output ∧
    output ≤ freshBase w n source (transposeCopy n N w source output) ∧
    output ≤ freshBase N w (paddedCopy n N w source output) output ∧
    output ≤ transposeCopy n N w source output ∧
    paddedCopy n N w source output ≤ finish n N w source output := by
  have hNW := Nat.mul_le_mul_right (2*w) hN
  dsimp [transposeCopy,paddedCopy,finish,workspaceEnd,transposeBase,freshBase,side]
  constructor <;> try nlinarith
  constructor <;> try nlinarith
  constructor <;> try nlinarith
  constructor <;> try nlinarith
  constructor <;> try nlinarith
  constructor <;> try nlinarith
  constructor <;> nlinarith

end NLAStructuredGeneratorColumnBounds
