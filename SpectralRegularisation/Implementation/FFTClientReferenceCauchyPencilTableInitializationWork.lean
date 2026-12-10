module

/- Attributed higher-client port of ReferenceCauchyPencilTableInitializationWork; original
guarded source SHA256 9088cbfc43e1f52378ae843cf0051470cb0cd57d4d598981585a00495c60a20e.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableRowLoopWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilTableInitialization
open DeterministicSpectralRegularisation NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilTableInvariant NLAFFTClientReferenceCauchyPencilTableMemory

theorem scratch_below_finalEnd (radix n S : ℕ) :
    S≤NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n S := by
  have hn:=NLAFFTClientReferenceCauchyPencilScalarEntry.scalar_node_lower radix n S
  have h1:=NLAFFTClientReferenceCauchyPencilScalarEntry.multipoint_arena_lower radix
    (NLAFFTClientScalarCauchyEvaluationData.capacity n) (n+1) (NLAFFTClientScalarCauchyEvaluationData.firstArena radix n S)
  have h2:=NLAFFTClientReferenceCauchyPencilScalarEntry.multipoint_arena_lower radix
    (NLAFFTClientScalarCauchyEvaluationData.capacity n) (n+1) (NLAFFTClientScalarCauchyEvaluationData.firstEnd radix n S)
  change NLAFFTClientScalarCauchyEvaluationData.firstArena radix n S≤NLAFFTClientScalarCauchyEvaluationData.firstEnd radix n S at h1
  change NLAFFTClientScalarCauchyEvaluationData.firstEnd radix n S≤NLAFFTClientScalarCauchyEvaluationData.outputBase radix n S at h2
  unfold NLAFFTClientScalarCauchyEvaluationData.firstArena at h1
  unfold NLAFFTClientScalarCauchyEvaluationData.finalEnd
  omega

theorem prefix_invariant (radix n k lambda left right B ticks : ℕ) (original s : MachineState)
    (h : NLAFFTClientReferenceCauchyPencilTablePrefix.Output radix n k lambda left right B ticks original s) :
    Invariant radix n k lambda left right B 0 original s := by
  have hb : B≤p0Base n k B := by unfold p0Base matrixGapEnd;omega
  have hp : p0Base n k B+2*samples n≤scratch n k B := by
    have hl:=p0_end_before_left n k B
    unfold scratch gatherRight
    omega
  have hs:=scratch_below_finalEnd radix n (scratch n k B)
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

end NLAFFTClientReferenceCauchyPencilTableInitialization
