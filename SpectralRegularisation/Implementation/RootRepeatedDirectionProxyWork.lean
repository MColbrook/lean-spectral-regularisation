module

public import SpectralRegularisation.Implementation.RootRecurrentIndividualDirectionsWork
public import SpectralRegularisation.Implementation.RootRecurrentAdjustedPenaltyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentDirection
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootReferenceContinuation
  NLAIndividualAllocatedDirections NLARootLocalStagePotential NLAFFTClientCauchyDenseCanonicalData

/-- The selected error matrix survives the actual second direction calculation. -/
theorem physical_frame {n k : ℕ} {f g : MachineState} (nd : f.indices 0=n)
    (live : StoredSpans n f.indices) (res : Result (input f) g k) :
    g.indices 0=n ∧ g.indices 118000+2*(n*n)≤g.indices 31 ∧
    g.indices 110014+2*n≤g.indices 31 ∧ g.indices 110015+2*n≤g.indices 31 ∧
    physicalE n g=physicalE n f := by
  obtain ⟨_,_,_,dim,fr,mem⟩:=ports f
  have n0:=dim.trans nd
  have ptr:=res.persistent.high 118000 (by decide) (Or.inr (by decide))
  have port : (input f).indices 118000=f.indices 118000:=rfl
  have a:=res.output_spans 110014 (by decide)
  have b:=res.output_spans 110015 (by decide)
  rw [n0,fr] at a b
  have grow:f.indices 31≤g.indices 31:=by omega
  have sp:=live.proxy
  refine ⟨res.dimension.trans n0,?_,a.2,b.2,?_⟩
  · rw [ptr,port];exact (by simpa only [Nat.mul_assoc] using sp : f.indices 118000+2*(n*n)≤f.indices 31).trans grow
  · unfold physicalE;rw [ptr,port]
    apply NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix (f.indices 31) _ _ _ f g
    · intro j hj
      exact (res.persistent.memory j (Or.inl (fr ▸ hj))).trans (congrFun mem j)
    · simpa only [Nat.mul_assoc] using sp
end NLARootRecurrentDirection
end
