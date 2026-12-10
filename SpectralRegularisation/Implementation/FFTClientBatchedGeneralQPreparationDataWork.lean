module

/- Attributed source port of BatchedGeneralQPreparationDataWork; original pinned source SHA256 87b4e83c157c593ab7cc9b13ea40aa5c68e7a64f427f97b924009f018b0034cb. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedMonicReciprocalCallerWork
public import SpectralRegularisation.Implementation.FFTClientBatchedRowReverseExecutionWork
public import SpectralRegularisation.Implementation.FFTClientBatchedScalarColumnProductCallerWork

@[expose] public section

/-! Concrete lifetimes for raw monic-Q preparation. The inverse is copied
before scratch reuse. The padded inverse and reversed rows precede the
prepared-row output, which itself precedes the new shared matrix scratch.
No end-of-finite-trace witness is used to choose any runtime address. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQPreparationData
open DeterministicSpectralRegularisation NLAFFTClientBatchedScalarColumnProductData

def monicBase (n width base : ℕ) : ℕ:=base+2*(width*n)
def inversePaddedBase (n width base : ℕ) : ℕ:=monicBase n width base+2*n
def preparedBase (n width base : ℕ) : ℕ:=NLAFFTClientBatchedMonicReciprocalData.workBase n (monicBase n width base)
def matrixArena (n width base : ℕ) : ℕ:=preparedBase n width base+2*(width*(n-1))+4*(n+1)

def productLayout (n width base : ℕ) : Layout:=
  {rows:=width,inner:=1,count:=n,keep:=n-1,left:=base,
    right:=inversePaddedBase n width base,output:=preparedBase n width base,
    arena:=matrixArena n width base}

def endAddress (K q R n width base : ℕ) : ℕ:=
  max (NLAFFTClientBatchedMonicReciprocalData.endAddress K n (monicBase n width base))
    (NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R (gridLayout (productLayout n width base)))

theorem prepared_base_eq (n width base : ℕ) :
    preparedBase n width base=monicBase n width base+2*n+2*(n+1) := rfl

theorem inverse_before_padding (n width base : ℕ) :
    monicBase n width base+2*(n-1) ≤ inversePaddedBase n width base := by
  dsimp only [inversePaddedBase]
  omega

theorem padding_before_product (n width base : ℕ) :
    inversePaddedBase n width base+2*n ≤ preparedBase n width base := by
  rw [prepared_base_eq]
  dsimp only [inversePaddedBase]
  omega

theorem reverse_before_product (n width base : ℕ) :
    base+2*(width*n) ≤ preparedBase n width base := by
  rw [prepared_base_eq]
  dsimp only [monicBase]
  omega

theorem product_domain (n width base : ℕ) :
    let L:=productLayout n width base
    L.keep ≤ 2*L.count+1 ∧
    L.left+2*(L.rows*(L.inner*L.count)+L.inner*L.count+L.count) ≤ L.arena ∧
    L.right+2*(L.inner*L.count+2*L.count) ≤ L.arena ∧
    L.output+2*(L.rows*L.keep+2*L.keep) ≤ L.arena ∧
    L.left+2*((L.rows*L.inner)*L.count) ≤ L.output ∧
    L.right+2*(L.inner*L.count) ≤ L.output := by
  simp only [productLayout,matrixArena,preparedBase,NLAFFTClientBatchedMonicReciprocalData.workBase,
    NLAFFTClientBatchedMonicReciprocalData.reversedBase,inversePaddedBase,monicBase,Nat.one_mul,Nat.mul_one]
  omega

theorem product_before_arena (n width base : ℕ) :
    preparedBase n width base+2*(width*(n-1)) ≤ matrixArena n width base := by
  dsimp only [matrixArena]
  omega

theorem base_before_monic (n width base : ℕ) : base ≤ monicBase n width base := by
  dsimp only [monicBase]
  omega

theorem base_before_arena (n width base : ℕ) : base ≤ matrixArena n width base := by
  rw [matrixArena,prepared_base_eq]
  have h:=base_before_monic n width base
  omega

end NLAFFTClientBatchedGeneralQPreparationData
