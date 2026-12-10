module

public import SpectralRegularisation.Implementation.RootBatchCorrectionBasisWitnessWork

@[expose] public section

/-! Transport the stored cofactor source, query and low parameter ports
under the footprint of an executed fast count. The correction takes the
new, actual frontier after publishing the per-label score words. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate
  NLAFFTClientResolventStoredSourceData NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix

theorem candidate_after_count {n r s lambda Q F S query X W B : ℕ} (D : SourceData n r s)
    (a b : MachineState) (inputs : NLALocalIterationCandidateData.Inputs n r s lambda Q F S query X W B a)
    (stored : Stored D lambda Q F S X W a) (live : Live n r s lambda Q F S query X W B)
    (ports : ∀ i,i<24 → b.indices i=a.indices i) (front : B≤b.indices 31) (mem : Prefix B a b) :
    NLALocalIterationCandidateData.Inputs n r s lambda Q F S query X W (b.indices 31) {b with pc:=0} ∧
    Stored D lambda Q F S X W {b with pc:=0} ∧
    Live n r s lambda Q F S query X W (b.indices 31) ∧
    vectorWords n b.memory query=vectorWords n a.memory query := by
  refine ⟨?_,?_,?_,nodeVector_prefix _ _ _ _ _ mem live.query⟩
  · exact ⟨(ports _ (by decide)).trans inputs.n_eq,(ports _ (by decide)).trans inputs.r_eq,
      (ports _ (by decide)).trans inputs.s_eq,(ports _ (by decide)).trans inputs.lambda_eq,
      (ports _ (by decide)).trans inputs.Q_eq,(ports _ (by decide)).trans inputs.F_eq,
      (ports _ (by decide)).trans inputs.S_eq,(ports _ (by decide)).trans inputs.z_eq,
      (ports _ (by decide)).trans inputs.X_eq,(ports _ (by decide)).trans inputs.W_eq,rfl⟩
  · exact ⟨(nodeVector_prefix _ _ _ _ _ mem live.nodes).trans stored.nodes,
      (rawMatrix_prefix _ _ _ _ _ _ mem live.q).trans stored.q,
      (rawMatrix_prefix _ _ _ _ _ _ mem live.f).trans stored.f,
      (rawMatrix_prefix _ _ _ _ _ _ mem live.leftFactor).trans stored.leftFactor,
      (rawMatrix_prefix _ _ _ _ _ _ mem live.x).trans stored.x,
      (rawMatrix_prefix _ _ _ _ _ _ mem live.w).trans stored.w⟩
  · exact ⟨live.nodes.trans front,live.q.trans front,live.f.trans front,live.leftFactor.trans front,
      live.query.trans front,live.x.trans front,live.w.trans front⟩

end NLARootBatch
end
