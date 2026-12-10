module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryTableInitializationWork; original source SHA256
c6187b7f85d037a80bed6d4fad909abafe78d45cbaab7e7e7ba6906fd20076d1. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryTableRowLoopWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryTableInitialization
open DeterministicSpectralRegularisation NLAFFTClientReferenceCauchyQueryLayout
open NLAFFTClientReferenceCauchyQueryTableInvariant NLAFFTClientReferenceCauchyQueryTableMemory

theorem scratch_below_finalEnd (radix n r S : ℕ) :
    S≤NLAFFTClientScalarCauchyQueryData.finalEnd radix n r S := by
  have hn:=NLAFFTClientReferenceCauchyQueryScalarEntry.scalar_node_lower radix n S
  have h1:=NLAFFTClientReferenceCauchyQueryScalarEntry.multipoint_arena_lower radix
    (NLAFFTClientScalarCauchyQueryData.capacity n) (r) (NLAFFTClientScalarCauchyQueryData.firstArena radix n S)
  have h2:=NLAFFTClientReferenceCauchyQueryScalarEntry.multipoint_arena_lower radix
    (NLAFFTClientScalarCauchyQueryData.capacity n) (r) (NLAFFTClientScalarCauchyQueryData.firstEnd radix n r S)
  change NLAFFTClientScalarCauchyQueryData.firstArena radix n S≤NLAFFTClientScalarCauchyQueryData.firstEnd radix n r S at h1
  change NLAFFTClientScalarCauchyQueryData.firstEnd radix n r S≤NLAFFTClientScalarCauchyQueryData.outputBase radix n r S at h2
  unfold NLAFFTClientScalarCauchyQueryData.finalEnd
  omega

theorem prefix_invariant (radix n k r queries lambda left right B ticks : ℕ) (original s : MachineState)
    (h : NLAFFTClientReferenceCauchyQueryTablePrefix.Output radix n k r queries lambda left right B ticks original s) :
    Invariant radix n k r queries lambda left right B 0 original s := by
  have hb : B≤p0Base n k r B := by unfold p0Base matrixGapEnd;omega
  have hp : p0Base n k r B+2*samples r≤scratch n k r B := by
    have hl:=p0_end_before_left n k r queries B
    unfold scratch gatherRight
    omega
  have hs:=scratch_below_finalEnd radix n r (scratch n k r B)
  refine ⟨h.cache,h.frontier,?_,h.values,?_,h.indices,h.reals⟩
  · intro row hr column hc hRank
    omega
  · intro x hx
    apply h.memory x
    · rcases hx with hx|hx
      · left;omega
      · right;omega
    · rcases hx with hx|hx
      · left;omega
      · exact Or.inr hx

end NLAFFTClientReferenceCauchyQueryTableInitialization
