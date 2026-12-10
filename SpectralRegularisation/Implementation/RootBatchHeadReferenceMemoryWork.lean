module

public import SpectralRegularisation.Implementation.RootBatchExactHeadShareOutputWork
public import SpectralRegularisation.Implementation.RootBatchExactHeadObservedGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLARootBatch.Gather NLARootBatch.ReferenceTransport
structure HeadMemory {n r l:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (pick:Selected D z) (levels:Fin n→ℕ) (R:Bool→CMatrix n)
    (d F G:ℕ) (a:MachineState):Prop where
  dim:a.indices 180000=n
  order:a.indices 187200=n
  cut:a.indices 185150=d
  raw:AbsoluteAdjugateSources D z pick a
  nodes:StoredVec z 113707 a
  bank:∀ side:Bool,StoredMat (R side).transpose (trianglePort side) a
  source:SourceView n levels D.X₀ D.W₀ D.eigenvals F a
  numer:NumeratorInputs D G a
  bound:G≤a.indices 31
theorem HeadMemory.move {n r l d F G:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {pick:Selected D z} {levels:Fin n→ℕ} {R:Bool→CMatrix n}
    {a b:MachineState} (h:HeadMemory D z pick levels R d F G a) (up:a.indices 31≤b.indices 31)
    (old:∀ x,x<a.indices 31 → b.memory x=a.memory x) (ports:∀ k,k∈sharedHeadPorts → b.indices k=a.indices k):
    HeadMemory D z pick levels R d F G b:=by
  have V:=h.source.transport (h.source.live.trans up) (fun x hx=>old x (hx.trans_le h.source.live))
    (fun k hk=>ports k (by simp only [sharedHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at hk ⊢;omega))
  have N:=h.numer.transport (fun x hx=>old x (hx.trans_le h.bound))
    (fun k hk=>ports k (by simp only [sharedHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at hk ⊢;omega))
  refine ⟨(ports _ (by decide)).trans h.dim,(ports _ (by decide)).trans h.order,(ports _ (by decide)).trans h.cut,
    adjugates_move h.raw (fun i hi=>ports i (by simp only [sharedHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega)) up old,
    h.nodes.move (ports _ (by decide)) up old,?_,V,N,h.bound.trans up⟩
  intro side
  exact (h.bank side).move (ports _ (by cases side <;> decide)) up old
end NLARootBatch.ExactHead
end
