module

/- Attributed source port of BatchedCorePackedLeafDataWork; original pinned source SHA256 0f0e977e99b98f89afcd60b39e5e26e46631dc061ecf58f82365da83fdd299ab. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCorePackedLeafCodeWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafRepackAlgebraWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCorePackedLeafData
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafRepackData
open NLAFFTClientBatchedCoreLeafBatchData NLAFFTClientBatchedCoreLeafBatchLoopData

def leafCapacity (L : Layout) : Layout := capacityLayout (leafLayout L)
def temporaryEnd (L : Layout) : ℕ := bufferEnd (leafCapacity L)
def scratchEnd (K q R : ℕ) (L : Layout) : ℕ :=
  NLAFFTClientBatchedCoreTwoProductFrame.scratchEnd K q R (leafCapacity L)

def closedClock (K q R : ℕ) (L : Layout) : ℕ :=
  NLAFFTClientBatchedCoreLeafRepackExecution.repackClock L+
    batches (leafLayout L)*roundBudget K q R (leafLayout L)+23

def MemoryFrame (K q R : ℕ) (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  ∀ z,(z<L.buffer ∨ temporaryEnd L≤z) →
    (z<L.output ∨ L.output+2*(L.beta*L.outputCount)≤z) →
    (z<L.arena ∨ scratchEnd K q R L≤z) → memory z=initial z

theorem fresh_le_leafBuffer (L : Layout) : L.buffer≤leafBuffer L := by
  dsimp only [leafBuffer,rightDestination,leftDestination]
  omega

theorem leafBuffer_le_temporaryEnd (L : Layout) : leafBuffer L≤temporaryEnd L := by
  dsimp only [temporaryEnd,leafCapacity,capacityLayout,leafLayout,bufferEnd,secondBase,
    firstBase,rightBase,leftBase,weightBase]
  omega

theorem leafBuffer_le_output (L : Layout) (v : RootValid (leafLayout L)) : leafBuffer L≤L.output :=
  (leafBuffer_le_temporaryEnd L).trans v.buffers_before

theorem output_from_repack (L : Layout) (initial memory : ℕ → ℝ) (hOut : leafBuffer L≤L.output)
    (hm : ∀ z,z<L.buffer ∨ leafBuffer L≤z → memory z=initial z) (col k : ℕ) :
    NLAFFTClientBatchedCoreLeafBatchLoopInvariant.outputValue L memory col k=
      NLAFFTClientBatchedCoreLeafBatchLoopInvariant.outputValue L initial col k := by
  apply Complex.ext
  · apply hm _ (Or.inr ?_)
    change leafBuffer L≤L.output+2*(col*L.outputCount+k)
    omega
  · apply hm _ (Or.inr ?_)
    change leafBuffer L≤L.output+2*(col*L.outputCount+k)+1
    omega

theorem frame_of_parts (K q R : ℕ) (L : Layout) (initial intermediate memory : ℕ → ℝ)
    (hr : ∀ z,z<L.buffer ∨ leafBuffer L≤z → intermediate z=initial z)
    (hl : NLAFFTClientBatchedCoreLeafBatchLoopData.MemoryFrame K q R (leafLayout L) intermediate memory) :
    MemoryFrame K q R L initial memory := by
  intro z hzB hzO hzA
  have hzB' : z<(leafLayout L).buffer ∨ bufferEnd (capacityLayout (leafLayout L))≤z := by
    rcases hzB with hz|hz
    · exact Or.inl (lt_of_lt_of_le hz (fresh_le_leafBuffer L))
    · exact Or.inr hz
  have hrz : intermediate z=initial z := by
    rcases hzB with hz|hz
    · exact hr z (Or.inl hz)
    · exact hr z (Or.inr ((leafBuffer_le_temporaryEnd L).trans hz))
  exact (hl z hzB' hzO hzA).trans hrz

end NLAFFTClientBatchedCorePackedLeafData
