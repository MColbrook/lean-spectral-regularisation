module

public import SpectralRegularisation

@[expose] public section

/-! Static ordinary-address arithmetic for the Cauchy table controller. One extra matrix
covers the coarse shifted stride frame; the extra2k before gathers covers every right-column
source-span shift. These definitions do not assume future execution results or allocate
memory by looking at a trace. -/
noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilLayout

def samples (n : ℕ) : ℕ:=n+1
def matrixGapEnd (n k B : ℕ) : ℕ:=B+2*((samples n+1)*k*k)
def p0Base (n k B : ℕ) : ℕ:=matrixGapEnd n k B
def evaluationBase (n k B : ℕ) : ℕ:=p0Base n k B+2*samples n
def gatherLeft (n k B : ℕ) : ℕ:=evaluationBase n k B+2*samples n+2*k
def gatherRight (n k B : ℕ) : ℕ:=gatherLeft n k B+2*n
def scratch (n k B : ℕ) : ℕ:=gatherRight n k B+2*n

theorem gather_after_shift_gap (n k B : ℕ) : B+2*k≤gatherLeft n k B := by
  simp only [gatherLeft,evaluationBase,p0Base,matrixGapEnd]
  omega

theorem gather_sources_before_scratch (n k B : ℕ) :
    gatherLeft n k B+2*n≤scratch n k B ∧ gatherRight n k B+2*n≤scratch n k B := by
  simp only [scratch,gatherRight]
  omega

theorem stable_evaluations_before_scratch (n k B : ℕ) :
    p0Base n k B+2*samples n≤evaluationBase n k B ∧
    evaluationBase n k B+2*samples n≤scratch n k B := by
  simp only [evaluationBase,scratch,gatherRight,gatherLeft]
  omega

theorem scatter_coarse_end (n k B entry : ℕ) (he : entry<k*k) :
    B+2*entry+2*(samples n)*(k*k)≤p0Base n k B := by
  simp only [p0Base,matrixGapEnd]
  nlinarith only [he]

theorem right_column_gather_separation (n k B source column : ℕ)
    (hSource : source+2*n*k≤B) (hColumn : column<k) :
    (source+2*column)+2*n*k≤gatherRight n k B := by
  have hGap:=gather_after_shift_gap n k B
  dsimp only [gatherRight]
  omega

theorem complete_matrices_before_values (n k B : ℕ) :
    B+2*(samples n*k*k)≤p0Base n k B := by
  simp only [p0Base,matrixGapEnd]
  nlinarith only [Nat.zero_le (k*k)]

end NLAReferenceCauchyPencilLayout
