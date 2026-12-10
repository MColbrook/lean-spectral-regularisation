module

public import SpectralRegularisation.Implementation.RootBatchCompactRankSourceTransfersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.RankStorage
open Matrix DeterministicSpectralRegularisation NLAGeneralRectangularProductWords NLARootBatch.Gather
 NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData NLARootBatch.ExactHead
 NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Pairing NLARootBatch.ReferenceTransport

theorem SourceTransfers.head_memory {n r l d F G limit : ℕ}{levels : Fin n→ℕ}{R : Bool→CMatrix n}
    {D : SourceData n r l}{z : Fin n→ℂ}{pick : Selected D z}{a b : MachineState}
    (m : SourceTransfers n r l a b)(actual : HeadMemory D z pick levels R d F G a)
    (source : F≤limit)(numer : G≤limit)(bound : limit≤b.indices 31)
    (bank : ∀ side,a.indices (trianglePort side)+2*(n*n)≤limit)
    (keep : ∀ t,t<limit → b.memory t=a.memory t)
    (port : ∀ i∈[180000,187200,185150,181210,181211,181212,181213,114003,114352,120002,120003,120004,
      178111,178241],b.indices i=a.indices i) : HeadMemory D z pick levels R d F G b := by
  have sources:=actual.source.transport (source.trans bound) (fun x hx=>keep x (hx.trans_le source)) (by
    intro k hk;apply port
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk ⊢
    omega)
  have raw:=actual.numer.transport (fun x hx=>keep x (hx.trans_le numer)) (by
    intro k hk;apply port
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk ⊢
    omega)
  refine ⟨(port _ (by decide)).trans actual.dim,(port _ (by decide)).trans actual.order,(port _ (by decide)).trans actual.cut,
    m.adjugates actual.raw (by intro i h;apply port;rcases (show i=181210 ∨ i=181211 by simpa using h) with rfl|rfl <;> decide),
    ⟨m.node.vector.trans actual.nodes.data,m.node.live⟩,?_,sources,raw,numer.trans bound⟩
  intro side
  have ip:=port (trianglePort side) (by cases side <;>decide)
  refine ⟨?_,by rw [ip];exact (bank side).trans bound⟩
  rw [ip,←(actual.bank side).data]
  funext i j
  apply read_prefix _ _ _ _ _ keep
  exact (left_end _ n n _ _ i.isLt j.isLt).trans (by simpa only [Nat.mul_assoc] using bank side)

theorem SourceTransfers.pair_and_heads {n r l : ℕ}{a b : MachineState} (m : SourceTransfers n r l a b)
    (pairs : Fin n→ℂ) (heads : Bool→Fin n→ℝ)
    (pair : ∀ i : Fin n, NLAPolynomialDegree.readComplex a.memory (a.indices 140017) i.val=pairs i)
    (head : ∀ side (i : Fin n), a.memory (a.indices (leasedSlot side)+i.val)=heads side i) :
    (∀ i : Fin n, NLAPolynomialDegree.readComplex b.memory (b.indices 140017) i.val=pairs i) ∧
    ∀ side (i : Fin n), b.memory (b.indices (leasedSlot side)+i.val)=heads side i := by
  refine ⟨fun i=>(m.pair.read (by have:=i.isLt;omega)).trans (pair i),
    fun side i=>((m.head side).data i.val i.isLt).trans (head side i)⟩
end NLARootBatch.RankStorage
end
