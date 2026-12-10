module

/- Attributed source port of BatchedGeneralQLiftDataWork; original pinned source SHA256 f65107cb3f6c482e9d6e132d2c107c7803073b0e608e3d3d5312729e311d48ea. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.BatchedGeneralQOrderLiftWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductDataWork
public import SpectralRegularisation.Implementation.FFTClientBatchedOrdinaryRowPaddingWork

@[expose] public section

/-! Constant-order lift addresses. Only coefficient order is enlarged;
width and RHS count are kept exactly. Persistent U/V/W words precede
the actual padding destinations and stopped-core allocator. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQLiftData
open NLABatchedGeneralQOrderLift

structure Layout where
  n : ℕ
  width : ℕ
  rhs : ℕ
  weights : ℕ
  left : ℕ
  right : ℕ
  base : ℕ

def leftBase (L : Layout) : ℕ:=L.base+2*(L.n+1)
def rightBase (L : Layout) : ℕ:=leftBase L+2*(L.width*order L.n)+2*(L.n+1)
def buffer (L : Layout) : ℕ:=rightBase L+2*(L.rhs*order L.n)+2*order L.n

def coreLayout (L : Layout) : NLAFFTClientBatchedCoreTwoProductData.Layout:=
  {order:=1,alpha:=L.width,beta:=L.rhs,channels:=1,halfPrecision:=order L.n,
    weightCount:=L.n,outputCount:=coreCount L.n,shift:=0,mode:=1,weights:=L.weights,
    left:=leftBase L,right:=rightBase L,buffer:=buffer L,output:=0,arena:=0}

theorem left_padding_separate (L : Layout) (h : L.left+2*(L.width*(L.n-1)) ≤ L.base) :
    L.left+2*(L.width*(L.n-1)+(L.n-1)) ≤ leftBase L := by
  dsimp only [leftBase]
  omega

theorem right_padding_separate (L : Layout) (h : L.right+2*(L.rhs*L.n) ≤ L.base) :
    L.right+2*(L.rhs*L.n+L.n) ≤ rightBase L := by
  dsimp only [rightBase,leftBase]
  omega

theorem left_before_right (L : Layout) : leftBase L+2*(L.width*order L.n) ≤ rightBase L := by
  dsimp only [rightBase]
  omega

theorem base_before_left (L : Layout) : L.base ≤ leftBase L := by dsimp only [leftBase];omega
theorem base_before_buffer (L : Layout) : L.base ≤ buffer L := by dsimp only [buffer,rightBase,leftBase];omega

theorem core_storage (L : Layout) (h : L.weights+2*(L.width*L.n) ≤ L.base) :
    (coreLayout L).weights+2*((coreLayout L).alpha*(coreLayout L).weightCount) ≤ (coreLayout L).buffer ∧
    (coreLayout L).left+2*((coreLayout L).alpha*(coreLayout L).halfPrecision) ≤ (coreLayout L).buffer ∧
    (coreLayout L).right+2*((coreLayout L).beta*(coreLayout L).halfPrecision) ≤ (coreLayout L).buffer := by
  change L.weights+2*(L.width*L.n) ≤ buffer L ∧
    leftBase L+2*(L.width*order L.n) ≤ buffer L ∧
    rightBase L+2*(L.rhs*order L.n) ≤ buffer L
  refine ⟨h.trans (base_before_buffer L),?_,?_⟩
  · dsimp only [buffer,rightBase]
    omega
  · dsimp only [buffer]
    omega

theorem core_rate_domain (L : Layout) (hw : L.width ≤ 16*L.n) :
    0<(coreLayout L).halfPrecision ∧
    (coreLayout L).alpha ≤ 16*(coreLayout L).halfPrecision ∧
    (coreLayout L).weightCount ≤ (coreLayout L).halfPrecision ∧
    (coreLayout L).outputCount ≤ 16*(coreLayout L).halfPrecision := by
  have hn:=weight_count_le L.n
  have hp:=core_count_bound L.n
  have ho:=order_positive L.n
  simp only [coreLayout]
  omega

end NLAFFTClientBatchedGeneralQLiftData
