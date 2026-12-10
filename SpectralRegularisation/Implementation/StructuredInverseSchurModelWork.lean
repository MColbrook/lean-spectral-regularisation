module

public import SpectralRegularisation.Implementation.StructuredInverseSchurProgramWork
public import SpectralRegularisation.Implementation.StructuredSchurBlockDisplacementWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseSchurModel
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot NLAStructuredInverseSchurProgram

def leftValues (d : Data) (memory : ℕ → ℝ) (i : Fin d.n) : ℂ :=
  NLANodewiseQuotient.complexWord memory (d.leftNodes+2*i.val)
def rightValues (d : Data) (memory : ℕ → ℝ) (i : Fin d.n) : ℂ :=
  NLANodewiseQuotient.complexWord memory (d.rightNodes+2*i.val)
def LU (d : Data) (memory : ℕ → ℝ) := readRect memory d.k d.n d.n*readRect memory d.u1 d.n d.w
def RV (d : Data) (memory : ℕ → ℝ) := readRect memory d.v1 d.w d.n*readRect memory d.k d.n d.n
def US (d : Data) (memory : ℕ → ℝ) := readRect memory d.u2 d.n d.w-
  readRect memory d.c d.n d.n*readRect memory d.k d.n d.n*readRect memory d.u1 d.n d.w
def VS (d : Data) (memory : ℕ → ℝ) := readRect memory d.v2 d.w d.n-
  readRect memory d.v1 d.w d.n*readRect memory d.k d.n d.n*readRect memory d.b d.n d.n
def P (d : Data) (memory : ℕ → ℝ) := readRect memory d.k d.n d.n*readRect memory d.b d.n d.n
def Q (d : Data) (memory : ℕ → ℝ) := readRect memory d.c d.n d.n*readRect memory d.k d.n d.n
def S (d : Data) (memory : ℕ → ℝ) := readRect memory d.lowerRight d.n d.n-Q d memory*readRect memory d.b d.n d.n

def OriginalDisplacement (d : Data) (memory : ℕ → ℝ) (M : CMatrix d.n) : Prop :=
  Matrix.fromBlocks (Matrix.diagonal (leftValues d memory)) 0 0 (Matrix.diagonal (rightValues d memory))*
      Matrix.fromBlocks M (readRect memory d.b d.n d.n) (readRect memory d.c d.n d.n) (readRect memory d.lowerRight d.n d.n)-
    Matrix.fromBlocks M (readRect memory d.b d.n d.n) (readRect memory d.c d.n d.n) (readRect memory d.lowerRight d.n d.n)*
      Matrix.fromBlocks (Matrix.diagonal (leftValues d memory)) 0 0 (Matrix.diagonal (rightValues d memory)) =
    Matrix.fromRows (readRect memory d.u1 d.n d.w) (readRect memory d.u2 d.n d.w)*
      Matrix.fromCols (readRect memory d.v1 d.w d.n) (readRect memory d.v2 d.w d.n)

theorem upper_displacement (d : Data) (memory : ℕ → ℝ) (M : CMatrix d.n)
    (hKM : readRect memory d.k d.n d.n*M = 1) (hMK : M*readRect memory d.k d.n d.n = 1)
    (hDisp : OriginalDisplacement d memory M) :
    Matrix.diagonal (leftValues d memory)*P d memory-P d memory*Matrix.diagonal (rightValues d memory) = LU d memory*VS d memory :=
  NLAStructuredSchurBlockDisplacement.upper_right_from_full_displacement M _ _ _ _ _ _ _ _ _ _ hKM hMK hDisp

theorem lower_displacement (d : Data) (memory : ℕ → ℝ) (M : CMatrix d.n)
    (hKM : readRect memory d.k d.n d.n*M = 1) (hMK : M*readRect memory d.k d.n d.n = 1)
    (hDisp : OriginalDisplacement d memory M) :
    Matrix.diagonal (rightValues d memory)*Q d memory-Q d memory*Matrix.diagonal (leftValues d memory) = US d memory*RV d memory :=
  NLAStructuredSchurBlockDisplacement.lower_left_from_full_displacement M _ _ _ _ _ _ _ _ _ _ hKM hMK hDisp

theorem schur_displacement (d : Data) (memory : ℕ → ℝ) (M : CMatrix d.n)
    (hKM : readRect memory d.k d.n d.n*M = 1) (hMK : M*readRect memory d.k d.n d.n = 1)
    (hDisp : OriginalDisplacement d memory M) :
    Matrix.diagonal (rightValues d memory)*S d memory-S d memory*Matrix.diagonal (rightValues d memory) = US d memory*VS d memory :=
  NLAStructuredCorrection.schur_generator_factors M _ _ _ _ _ _ _ _ _ _ hKM hMK hDisp

end NLAStructuredInverseSchurModel
