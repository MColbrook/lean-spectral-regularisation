module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryTableMeaningWork
public import SpectralRegularisation.Implementation.RootGeneralCandidateAddressesWork

@[expose] public section

/-! The physical auxiliary input is recovered from the very same normalized
candidate execution. Its cached addresses point to the original live node
and Q arrays, and its generator points to the newly divided cofactor table. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryLayout
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLASourceDiagonalisationAccuracy
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData
  NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix

theorem adoption_inputs {n r s lambda Q F S z X W B : ℕ} (D : SourceData n r s)
    {a f : MachineState} {C : Choices D (vectorWords n a.memory z)}
    (stored : NLARootGeneralCandidate.Stored D lambda Q F S X W a)
    (live : NLARootGeneralCandidate.Live n r s lambda Q F S z X W B)
    (good : NLARootGeneralCandidate.ScaledState C f)
    (cache : NLALocalIterationCandidateData.Cache n r s lambda Q F S z X W B f)
    (grow : B ≤ f.indices 31) (mem : Prefix B a f) :
    let g : Layout:=⟨n,r,lambda,z,Q,f.indices 125022,f.indices 31⟩
    memoryLayout f=g ∧ Live g ∧
      Raw g D.eigenvals (vectorWords n a.memory z) D.Q (rawMatrix f.memory (f.indices 125022) r n) f := by
  dsimp only
  have desc : memoryLayout f=⟨n,r,lambda,z,Q,f.indices 125022,f.indices 31⟩ := by
    unfold memoryLayout
    rw [good.dimension,good.right_rank,cache.lambda_eq,cache.z_eq,cache.Q_eq]
  refine ⟨desc,⟨live.nodes.trans grow,live.query.trans grow,live.q.trans grow,?_⟩,
    ⟨(nodeVector_prefix _ _ _ _ _ mem live.nodes).trans stored.nodes,nodeVector_prefix _ _ _ _ _ mem live.query,
    (rawMatrix_prefix _ _ _ _ _ _ mem live.q).trans stored.q,rfl⟩⟩
  simpa only [Nat.mul_assoc] using good.scaled_live

end NLARootGeneralAuxiliaryLayout
end
