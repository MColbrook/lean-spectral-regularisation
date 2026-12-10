module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryLayoutWork; original source SHA256
0385d51f8acf7e8cc67bda20b7e7a36e80bdd518480230ba99ca0b9621d46bfa. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation

@[expose] public section

/-! Static ordinary-address arithmetic for the Cauchy table controller. One extra matrix
covers the coarse shifted stride frame; the extra2k before gathers covers every right-column
source-span shift. These definitions do not assume future execution results or allocate
memory by looking at a trace. -/
noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryLayout

def samples (r : ℕ) : ℕ:=r
def matrixGapEnd (n k r B : ℕ) : ℕ:=B+2*((samples r+1)*k*k)
def p0Base (n k r B : ℕ) : ℕ:=matrixGapEnd n k r B
def evaluationBase (n k r B : ℕ) : ℕ:=p0Base n k r B+2*samples r
def gatherLeft (n k r B : ℕ) : ℕ:=evaluationBase n k r B+2*samples r+2*k
def gatherRight (n k r B : ℕ) : ℕ:=gatherLeft n k r B+2*n
def scratch (n k r B : ℕ) : ℕ:=gatherRight n k r B+2*n

theorem gather_after_shift_gap (n k r B : ℕ) : B+2*k≤gatherLeft n k r B := by
  simp only [gatherLeft,evaluationBase,p0Base,matrixGapEnd]
  omega

theorem gather_sources_before_scratch (n k r B : ℕ) :
    gatherLeft n k r B+2*n≤scratch n k r B ∧ gatherRight n k r B+2*n≤scratch n k r B := by
  simp only [scratch,gatherRight]
  omega

theorem stable_evaluations_before_scratch (n k r B : ℕ) :
    p0Base n k r B+2*samples r≤evaluationBase n k r B ∧
    evaluationBase n k r B+2*samples r≤scratch n k r B := by
  simp only [evaluationBase,scratch,gatherRight,gatherLeft]
  omega

theorem scatter_coarse_end (n k r B entry : ℕ) (he : entry<k*k) :
    B+2*entry+2*(samples r)*(k*k)≤p0Base n k r B := by
  simp only [p0Base,matrixGapEnd]
  nlinarith only [he]

theorem right_column_gather_separation (n k r B source column : ℕ)
    (hSource : source+2*n*k≤B) (hColumn : column<k) :
    (source+2*column)+2*n*k≤gatherRight n k r B := by
  have hGap:=gather_after_shift_gap n k r B
  dsimp only [gatherRight]
  omega

theorem complete_matrices_before_values (n k r B : ℕ) :
    B+2*(samples r*k*k)≤p0Base n k r B := by
  simp only [p0Base,matrixGapEnd]
  nlinarith only [Nat.zero_le (k*k)]

end NLAFFTClientReferenceCauchyQueryLayout
