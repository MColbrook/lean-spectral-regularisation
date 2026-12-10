module

public import SpectralRegularisation.Implementation.QuotientProductDFSCachedWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSSpectrumGeometry
open DeterministicSpectralRegularisation
open NLAQuotientProductBFSShape NLAQuotientProductDFSCached

def startBlock (left : Bool) : ℕ := if left then 5 else 11
def inputRegister (left : Bool) : ℕ := if left then 73104 else 73105
def outputRegister (left : Bool) : ℕ := if left then 73116 else 73117
def target (h arena : ℕ) (left : Bool) : ℕ := if left then arena+4*2^h else arena+12*2^h

theorem target_eq (h arena S : ℕ) (left : Bool) (s : MachineState) (hn : NodeData h arena S s) :
    s.indices (outputRegister left)=target h arena left := by
 cases left with
 | false => exact hn.shape.right_eq
 | true => exact hn.shape.left_eq

theorem volume (h : ℕ) : 2^(h/2+1)*coefficientDim h=4*2^h := by
 rw [←transformLength_eq h]
 exact transform_volume h

theorem span (h : ℕ) :
    NLAQuotientFFTInvariant.bufferSpan (h/2+1) (coefficientDim h)=8*2^h := by
 unfold NLAQuotientFFTInvariant.bufferSpan
 rw [volume]
 ring

theorem arena_end (h arena : ℕ) :
    NLAQuotientFFTInvariant.arenaEnd (h/2+1) (coefficientDim h) (arena+28*2^h)=arena+44*2^h := by
 unfold NLAQuotientFFTInvariant.arenaEnd
 rw [volume]
 ring

theorem root_capacity (h : ℕ) : runtimeStep h*2^((h/2+1)-1)=coefficientDim h := by
 simpa only [Nat.add_sub_cancel,blockCount] using runtimeStep_capacity h

theorem target_ge (h arena : ℕ) (left : Bool) : arena ≤ target h arena left := by
 cases left <;> simp [target] <;> omega

theorem target_before (h arena : ℕ) (left : Bool) :
    target h arena left+8*2^h ≤ arena+28*2^h := by
 cases left <;> simp [target] <;> omega

theorem packing_separate (h arena source : ℕ) (left : Bool) (hs : source+2*2^h ≤ arena) :
    source+2*blockCount h*blockWidth h ≤ target h arena left := by
 have hc:=capacity_factorization h
 have ht:=target_ge h arena left
 have he : 2*blockCount h*blockWidth h=2*(blockCount h*blockWidth h) := by ring
 rw [he,hc]
 omega

theorem copy_separate (h arena pointer : ℕ) (left : Bool)
    (hp : pointer=target h arena left ∨ pointer=arena+28*2^h ∨
      pointer=arena+28*2^h+NLAQuotientFFTInvariant.bufferSpan (h/2+1) (coefficientDim h)) :
    pointer=target h arena left ∨
      target h arena left+2*(transformLength h*coefficientDim h) ≤ pointer := by
 have ht:=target_before h arena left
 have hv:=transform_volume h
 rcases hp with hp|hp|hp
 · exact Or.inl hp
 · right
   rw [hp,hv]
   omega
 · right
   rw [hp,hv,span]
   omega

end NLAQuotientProductDFSSpectrumGeometry
