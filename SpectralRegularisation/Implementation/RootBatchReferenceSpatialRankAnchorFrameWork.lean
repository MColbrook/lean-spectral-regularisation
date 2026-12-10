module

public import SpectralRegularisation.Implementation.RootBatchReferenceCheckpointForRankAndAtlasWork

@[expose] public section
noncomputable section
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.LaneGuard NLARootBatch.LocalTarget NLARootBatch.MomentConstruction
theorem saved_hierarchy_key_after_anchor {a f:MachineState}
    (keep:∀i:ℕ,6 < i → i < 220000 → i∉[107700,107710,130801,194050] → f.indices i=a.indices i)
    (side:Bool){u v:ℕ}(key:(u,v)∈sourceControlPairs):
    f.indices (permanentGeometryPort side v)=a.indices (permanentGeometryPort side v):=by
  simp only [sourceControlPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at key
  rcases key with h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩:=h <;> cases side <;> apply keep <;> decide

theorem resident_after_rank_anchor {n d prec T floor dir : ℕ}{x:Fin (n-d)→ℂ}{side:Bool}{R:ℕ→ℕ→ℂ}{a f:MachineState}
    (resident:ResidentSpatialSide side x prec T floor dir R a)(top:f.indices 31=a.indices 31)(mem:f.memory=a.memory)
    (keep:∀i:ℕ,6 < i → i < 220000 → i∉[107700,107710,130801,194050] → f.indices i=a.indices i):
    ResidentSpatialSide side x prec T floor dir R f:=
  resident.transport top.ge (fun i _ _=>congrFun mem i) (fun i _ _=>congrFun mem i)
    (fun _ _ h=>saved_hierarchy_key_after_anchor keep side h)

end NLARootBatch.MomentGeometry
end
