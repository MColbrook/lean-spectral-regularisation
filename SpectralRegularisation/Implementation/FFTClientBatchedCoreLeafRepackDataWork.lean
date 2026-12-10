module

/- Attributed source port of BatchedCoreLeafRepackDataWork; original pinned source SHA256 ed88082e7818fe0cde08400aac2c2a08c300dd62878d6d466548353f12a270bb. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafBatchLoopCallerWork
public import SpectralRegularisation.Implementation.StridedRowCopyExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafRepackData
open NLAFFTClientBatchedCoreTwoProductData

def leftRows (L : Layout) : ℕ := L.alpha*L.channels
def rightRows (L : Layout) : ℕ := L.beta*L.channels
def leftDestination (L : Layout) : ℕ := L.buffer
def rightDestination (L : Layout) : ℕ := leftDestination L+4*leftRows L*L.halfPrecision
def leafBuffer (L : Layout) : ℕ :=
  rightDestination L+4*(rightRows L+L.channels+1)*L.halfPrecision

def leafLayout (L : Layout) : Layout :=
  {L with
    left:=leftDestination L,right:=rightDestination L,
    buffer:=leafBuffer L,mode:=1}

theorem destinations_ordered (L : Layout) :
    L.buffer=leftDestination L ∧ leftDestination L≤rightDestination L ∧
      rightDestination L+rightRows L*(2*twicePrecision L)≤leafBuffer L := by
  refine ⟨rfl,?_,?_⟩
  · dsimp only [rightDestination]
    omega
  · dsimp only [leafBuffer,twicePrecision]
    nlinarith only [Nat.zero_le (L.channels*L.halfPrecision),Nat.zero_le L.halfPrecision]

theorem left_destination_end (L : Layout) :
    leftDestination L+leftRows L*(2*twicePrecision L)=rightDestination L := by
  dsimp only [rightDestination,twicePrecision]
  ring

theorem left_read_before_buffer (L : Layout) :
    NLABatchedCoreTwoProductWindowReference.sourceReadEnd (leftLayout (leafLayout L))≤leafBuffer L := by
  dsimp only [NLABatchedCoreTwoProductWindowReference.sourceReadEnd,leftLayout,leafLayout,
    leafBuffer,rightDestination,leftRows,rightRows,twicePrecision]
  nlinarith only [Nat.zero_le (L.beta*L.channels*L.halfPrecision),Nat.zero_le L.halfPrecision]

theorem right_read_before_buffer (L : Layout) :
    NLABatchedCoreTwoProductWindowReference.sourceReadEnd (rightLayout (leafLayout L))≤leafBuffer L := by
  dsimp only [NLABatchedCoreTwoProductWindowReference.sourceReadEnd,rightLayout,leafLayout,
    leafBuffer,rightDestination,rightRows,twicePrecision]
  nlinarith only [Nat.zero_le L.halfPrecision]

end NLAFFTClientBatchedCoreLeafRepackData
