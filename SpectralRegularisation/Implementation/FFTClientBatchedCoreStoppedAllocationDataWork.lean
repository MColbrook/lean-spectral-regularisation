module

/- Attributed source port of BatchedCoreStoppedAllocationDataWork; original pinned source SHA256 c399e287ad8c2566516f29aace7abe0f398117ae4f1e6d40685ae3e5ef44c325. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedRootStorageWork

@[expose] public section

/-! Concrete finite source/temporary/output placement. The cubic address
reservation is computed by finitely many Nat operations, not cleared. -/
noncomputable section
namespace NLAFFTClientBatchedCoreStoppedAllocationData
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedData NLAFFTClientBatchedCoreStoppedRootStorage

def fresh (L : Layout) : ℕ := L.buffer+4*L.halfPrecision+2*L.weightCount

def common (L : Layout) : ℕ := fresh L+(L.halfPrecision+2)*(2*(L.alpha+L.beta)*L.halfPrecision)

def output (L : Layout) : ℕ := common L+64*(dimensionCap L)^3

def arena (L : Layout) : ℕ := output L+2*(L.beta*L.outputCount)

def allocated (L : Layout) : Layout :=
  {L with order:=1,channels:=1,mode:=1,buffer:=fresh L,output:=output L,arena:=arena L}

theorem allocated_common (L : Layout) : commonBuffer (allocated L)=common L := by
  dsimp only [commonBuffer,slotLeft,slotWords,allocated,common]

theorem allocated_dimensionCap (L : Layout) : dimensionCap (allocated L)=dimensionCap L := rfl

theorem allocated_storage (L : Layout) (hN : 0<L.halfPrecision) (ha : L.alpha ≤ L.halfPrecision)
    (hU : L.weights+2*(L.alpha*L.weightCount) ≤ L.buffer)
    (hV : L.left+2*(L.alpha*L.halfPrecision) ≤ L.buffer)
    (hW : L.right+2*(L.beta*L.halfPrecision) ≤ L.buffer) : RootStorage (allocated L) := by
  refine ⟨rfl,hN,ha,?_,?_,?_,?_,?_⟩
  · dsimp only [allocated,fresh]
    omega
  · dsimp only [allocated,fresh]
    omega
  · dsimp only [allocated,fresh]
    omega
  · rw [allocated_common,allocated_dimensionCap]
    exact le_rfl
  · exact le_rfl

end NLAFFTClientBatchedCoreStoppedAllocationData
