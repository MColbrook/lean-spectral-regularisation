module

public import SpectralRegularisation.Implementation.RootBatchCompactRankSemanticWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.RankStorage
open Matrix DeterministicSpectralRegularisation NLAGeneralRectangularProductWords NLARootBatch.Gather
 NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData NLARootBatch.ExactHead
 NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Pairing
theorem live_rank_fields {n r l d F G : ℕ}{levels : Fin n→ℕ}{R : Bool→CMatrix n}
    {D : SourceData n r l}{z : Fin n→ℂ}{pick : Selected D z}{a : MachineState}
    (call : CallSource D z a)(head : HeadMemory D z pick levels R d F G a)
    (pair : a.indices 140017+2*n≤a.indices 187480)
    (headR : a.indices 187480+n≤a.indices 187481)(headL : a.indices 187481+n≤a.indices 31) :
    ∀ x∈compactFields,a.indices x.1+numericWidth n r l x.2≤a.indices 31 := by
  intro x hx
  simp only [compactFields,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact call.lambda
  · exact call.q
  · exact call.f
  · change a.indices 187172+2*(n*l)≤_
    simpa only [Nat.mul_comm n l] using call.sh
  · change a.indices 113711+2*(n*r)≤_
    simpa only [Nat.mul_comm n r] using head.raw.rawR
  · exact head.raw.rawL
  · change a.indices 140017+2*n≤_;omega
  · change a.indices 187480+n≤_;omega
  · exact headL
end NLARootBatch.RankStorage
end
