module

public import SpectralRegularisation.Implementation.RootBatchPairProducesHeadMemoryWork
public import SpectralRegularisation.Implementation.RootBatchGrowingCacheReadPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLARootBatch.ReferenceTransport NLARootBatch.Log.Pack NLARootLocalStagePotential NLAResolventTrueVectors
structure ReferenceHeadView {n:ℕ}(lv:Fin n→ℕ)(X W:CMatrix n)(poles:Fin n→ℂ)(R:Bool→CMatrix n)(d F:ℕ)(a:MachineState):Prop where
  dim:a.indices 180000=n
  cut:a.indices 185150=d
  banks:∀side,StoredMat (R side).transpose (trianglePort side) a
  source:SourceView n lv X W poles F a
theorem ReferenceHeadView.move {n d F:ℕ}{lv:Fin n→ℕ}{X W:CMatrix n}{v:Fin n→ℂ}{R:Bool→CMatrix n}{a b:MachineState}
    (V:ReferenceHeadView lv X W v R d F a)(up:a.indices 31≤b.indices 31)(mem:∀x,x<a.indices 31 → b.memory x=a.memory x)
    (keep:∀i,i∈persistentHeadPorts → b.indices i=a.indices i):ReferenceHeadView lv X W v R d F b:=by
  refine ⟨(keep _ (by decide)).trans V.dim,(keep _ (by decide)).trans V.cut,?_,?_⟩
  · intro side;exact (V.banks side).move (keep _ (by cases side <;> decide)) up mem
  · exact V.source.transport (V.source.live.trans up) (fun x hx=>mem x (hx.trans_le V.source.live)) (fun i hi=>keep i (by simp only [persistentHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega))
theorem actual_head_tables {p:Parameters}{r l d F k bank:ℕ}{D:SourceData p.n r l}{lv:Fin p.n→ℕ}{R:Bool→CMatrix p.n}{a:MachineState}
    (source:OrdinaryGrowingSource D k bank a)(cache:ReferenceHeadView lv D.X₀ D.W₀ D.eigenvals R d F a):
    OriginalHeadTables D lv R d F (a.indices 31) a:=by
  refine ⟨cache.dim,cache.cut,cache.banks,cache.source,?_,le_rfl⟩
  exact ⟨source.ranks.1,source.ranks.2,source.live.q,source.live.leftFactor,source.stored.q,source.stored.leftFactor⟩
end NLARootBatch.ExactHead
end
