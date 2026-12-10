module

public import SpectralRegularisation.Implementation.RootBatchFreshPencilReferencePortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24576
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation
def sourceQueryPorts:List ℕ:=[118000,120001,120002,120003,120004,130800,130802,130803,130804,131141,131202,
  180000,181210,181211,181212,181213,187610]
theorem pencil_query_ports {a f:MachineState}{t:ℕ}(run:execute readyFactors t a=some f):
    ∀k,k∈sourceQueryPorts → f.indices k=a.indices k:=by
  intro k h;apply execute_keeps_index _ _ _ _ _ _ run
  simp only [sourceQueryPorts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> unfold programKeepsIndex <;> decide +kernel
theorem source_query_above {k:ℕ}(hk:k∈sourceQueryPorts):98012≤k:=by
  simp only [sourceQueryPorts,List.mem_cons,List.not_mem_nil,or_false] at hk;omega
end NLARootBatch.Log.Pack
end
