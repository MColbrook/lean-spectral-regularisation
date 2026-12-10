module

/- Attributed source port of BatchedCoreStoppedDataWork; original pinned source SHA256 2137aef010aac8fdff850025ea08f7d3b2858c14f2629bfd294d8554f87d41e0. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedCodeWork

@[expose] public section

/-! Computed monotonically advancing source slots. These are explicit bounds
for finite memory operations, not an allocation consequence of an existential
upper frame. Reserving the gaps does not execute a zeroing loop. -/
noncomputable section
namespace NLAFFTClientBatchedCoreStoppedData
open NLAFFTClientBatchedCoreTwoProductData

def slotWords (L : Layout) : ℕ := 2*(L.alpha+L.beta)*L.halfPrecision
def leftWords (L : Layout) : ℕ := 2*L.alpha*L.halfPrecision
def slotLeft (L : Layout) (level : ℕ) : ℕ := L.buffer+level*slotWords L
def slotRight (L : Layout) (level : ℕ) : ℕ := slotLeft L level+leftWords L
def commonBuffer (L : Layout) : ℕ := slotLeft L (L.halfPrecision+2)

def currentLayout (L : Layout) (g N shift vs ws : ℕ) : Layout :=
  {L with order:=g,channels:=g,halfPrecision:=N,shift:=shift,left:=vs,right:=ws,buffer:=commonBuffer L}

def lowerLayout (L : Layout) (g h shift vs ws : ℕ) : Layout :=
  {currentLayout L g h shift vs ws with mode:=0}

theorem slotLeft_mono (L : Layout) (i j : ℕ) (hij : i ≤ j) :
    slotLeft L i ≤ slotLeft L j := by
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (slotWords L) hij) L.buffer

theorem slot_left_end (L : Layout) (level g N : ℕ) (hm : g*N=L.halfPrecision) :
    slotLeft L level+2*(L.alpha*g*N)=slotRight L level := by
  dsimp only [slotRight,leftWords]
  rw [show L.alpha*g*N=L.alpha*(g*N) by ring,hm]
  ring

theorem slot_right_end (L : Layout) (level g N : ℕ) (hm : g*N=L.halfPrecision) :
    slotRight L level+2*(L.beta*g*N)=slotLeft L (level+1) := by
  dsimp only [slotRight,leftWords,slotLeft,slotWords]
  rw [show L.beta*g*N=L.beta*(g*N) by ring,hm]
  ring

theorem slot_bounds (L : Layout) (level g N : ℕ) (hm : g*N=L.halfPrecision)
    (hl : level+1 ≤ L.halfPrecision+2) :
    slotLeft L level+2*(L.alpha*g*N) ≤ commonBuffer L ∧
    slotRight L level+2*(L.beta*g*N) ≤ commonBuffer L := by
  have hr:=slotLeft_mono L (level+1) (L.halfPrecision+2) hl
  rw [slot_right_end L level g N hm]
  refine ⟨?_,hr⟩
  rw [slot_left_end L level g N hm]
  have he:=slot_right_end L level g N hm
  change slotRight L level ≤ slotLeft L (L.halfPrecision+2)
  omega

theorem nonleaf_half_positive (alpha g h initialN : ℕ) (hg : 0<g)
    (hMass : g*(2*h)=initialN) (ha : alpha ≤ initialN) (hRun : 2*g<alpha) : 0<h := by
  nlinarith

theorem next_mass (g h initialN : ℕ) (hm : g*(2*h)=initialN) :
    (2*g)*h=initialN := by nlinarith only [hm]

theorem next_channels (alpha g order : ℕ) (ha : alpha ≤ order) (hRun : 2*g<alpha) :
    2*g ≤ order := by omega

theorem half_count (h : ℕ) : NLAThinProductBlocking.blockCount (2*h) 2=h := by
  have h0:=NLAThinProductBlocking.blockCount_cover (2*h) 2 (by decide)
  have h1:=NLAThinProductBlocking.blockCount_width_lt (2*h) 2 (by decide)
  omega

theorem precision_decreases (h : ℕ) (hh : 0<h) : h<2*h := by omega

theorem depth_room (initialN level N : ℕ) (hN : 0<N) (h : level+N ≤ initialN+1) :
    level+1 ≤ initialN+1 := by omega

end NLAFFTClientBatchedCoreStoppedData
