module

public import SpectralRegularisation.Implementation.RootBatchHeadReferenceMemoryWork
public import SpectralRegularisation.Implementation.RootBatchExactHeadObservedGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLARootBatch.Gather NLARootBatch.ReferenceTransport
def headDataPorts:List ℕ:=[113707,113711,113712,114003,114352,120002,120003,120004,178111,178241,180000,181210,181211,181212,181213,185150,187200]
theorem HeadMemory.move_data {n r l d F G:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {pick:Selected D z} {levels:Fin n→ℕ} {R:Bool→CMatrix n}
    {a b:MachineState} (h:HeadMemory D z pick levels R d F G a) (up:a.indices 31≤b.indices 31)
    (old:∀ x,x<a.indices 31 → b.memory x=a.memory x) (ports:∀ k,k∈headDataPorts → b.indices k=a.indices k):
    HeadMemory D z pick levels R d F G b:=by
  have V:=h.source.transport (h.source.live.trans up) (fun x hx=>old x (hx.trans_le h.source.live))
    (fun k hk=>ports k (by simp only [headDataPorts,List.mem_cons,List.not_mem_nil,or_false] at hk ⊢;omega))
  have N:=h.numer.transport (fun x hx=>old x (hx.trans_le h.bound))
    (fun k hk=>ports k (by simp only [headDataPorts,List.mem_cons,List.not_mem_nil,or_false] at hk ⊢;omega))
  refine ⟨(ports _ (by decide)).trans h.dim,(ports _ (by decide)).trans h.order,(ports _ (by decide)).trans h.cut,
    adjugates_move h.raw (fun i hi=>ports i (by simp only [headDataPorts,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega)) up old,
    h.nodes.move (ports _ (by decide)) up old,?_,V,N,h.bound.trans up⟩
  intro side
  exact (h.bank side).move (ports _ (by cases side <;> decide)) up old
end NLARootBatch.ExactHead
end
