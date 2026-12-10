module

/- Attributed source port of BatchedCoreArbitraryOrderDataWork; original pinned source SHA256 3647a1697ec33df7a80ff2f975571ffcdeed99c4005a115cedfd9340d2a454f7. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedAllocationDataWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRowPaddingWork

@[expose] public section

/-! Ordinary finite addresses for the arbitrary-order frontend. Only V is
shifted by N-n: this preserves the original modulo-X^n problem. Neither
the width nor the number of right-hand sides is padded to N. -/
noncomputable section
namespace NLAFFTClientBatchedCoreArbitraryOrderData
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedAllocationData
open NLAFFTClientBatchedCoreStoppedRootStorage

def gap (L : Layout) (N : ℕ) : ℕ := N-L.halfPrecision
def leftBase (L : Layout) : ℕ := L.buffer+2*L.halfPrecision
def rightBase (L : Layout) (N : ℕ) : ℕ := leftBase L+2*(L.alpha*N)
def sourceEnd (L : Layout) (N : ℕ) : ℕ := rightBase L N+2*(L.beta*N)

def padded (L : Layout) (N : ℕ) : Layout :=
  {L with
    order:=1
    channels:=1
    mode:=1
    halfPrecision:=N
    outputCount:=L.outputCount+gap L N
    shift:=0
    left:=leftBase L
    right:=rightBase L N
    buffer:=sourceEnd L N
    output:=0
    arena:=0}

def core (L : Layout) (N : ℕ) : Layout := allocated (padded L N)

/- The crop executes after the stopped call has returned. Its destination
can overwrite dead scratch; no inferred upper scratch frame is used. -/
def finalBase (L : Layout) (N : ℕ) : ℕ := (core L N).arena+2*(core L N).outputCount

theorem source_before_left (L : Layout)
    (hV : L.left+2*(L.alpha*L.halfPrecision) ≤ L.buffer) :
    L.left+2*(L.alpha*L.halfPrecision+L.halfPrecision) ≤ leftBase L := by
  dsimp only [leftBase]
  omega

theorem source_before_right (L : Layout) (N : ℕ)
    (hW : L.right+2*(L.beta*L.halfPrecision) ≤ L.buffer) :
    L.right+2*(L.beta*L.halfPrecision+L.halfPrecision) ≤ rightBase L N := by
  dsimp only [rightBase,leftBase]
  omega

theorem padded_storage (L : Layout) (N : ℕ) (hN : 0<N) (ha : L.alpha ≤ N)
    (hU : L.weights+2*(L.alpha*L.weightCount) ≤ L.buffer) : RootStorage (core L N) := by
  apply allocated_storage (padded L N) hN ha
  · dsimp only [padded,sourceEnd,rightBase,leftBase]
    omega
  · dsimp only [padded,sourceEnd,rightBase]
    omega
  · exact le_rfl

theorem core_dimensions (L : Layout) (N : ℕ) :
    (core L N).alpha=L.alpha ∧ (core L N).beta=L.beta ∧
      (core L N).halfPrecision=N ∧ (core L N).weightCount=L.weightCount ∧
      (core L N).outputCount=L.outputCount+gap L N ∧ (core L N).shift=0 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem padding_shift (L : Layout) (N : ℕ) (hn : L.halfPrecision ≤ N) :
    gap L N+L.halfPrecision=N := Nat.sub_add_cancel hn

theorem persistent_before_fresh (L : Layout) (N : ℕ)
    (hU : L.weights+2*(L.alpha*L.weightCount) ≤ L.buffer)
    (hV : L.left+2*(L.alpha*L.halfPrecision) ≤ L.buffer)
    (hW : L.right+2*(L.beta*L.halfPrecision) ≤ L.buffer) :
    L.weights+2*(L.alpha*L.weightCount) ≤ (core L N).buffer ∧
      L.left+2*(L.alpha*L.halfPrecision) ≤ (core L N).buffer ∧
      L.right+2*(L.beta*L.halfPrecision) ≤ (core L N).buffer := by
  have hb : L.buffer ≤ (core L N).buffer := by
    dsimp only [core,allocated,fresh,padded,sourceEnd,rightBase,leftBase]
    omega
  exact ⟨hU.trans hb,hV.trans hb,hW.trans hb⟩

theorem buffer_before_final (L : Layout) (N : ℕ) : L.buffer ≤ finalBase L N := by
  dsimp only [finalBase,core,allocated,arena,output,common,fresh,padded,
    sourceEnd,rightBase,leftBase]
  omega

end NLAFFTClientBatchedCoreArbitraryOrderData
