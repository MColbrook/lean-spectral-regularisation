module

public import SpectralRegularisation.Implementation.RootBatchOrdinaryGrowingSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLARootBatch.FactoredPerturbation
def persistentHeadPorts:List ℕ:=[114003, 114352, 120002, 120003, 120004, 178111, 178241, 180000, 185150]
theorem cache_port_high {i:ℕ}(h : i ∈ persistentHeadPorts) : 98012 ≤ i := by
  simp only [persistentHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at h;omega
theorem source_keeps_head_reads {a f:MachineState}{t:ℕ}(run:execute sourceAndSave t a=some f) (i:ℕ)(hi:i∈persistentHeadPorts):
    f.indices i=a.indices i:=by
  apply execute_keeps_index _ _ _ _ _ _ run
  simp only [persistentHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold programKeepsIndex <;> decide +kernel
theorem pencil_keeps_head_reads {a f:MachineState}{t:ℕ}(run:execute readyFactors t a=some f) (i:ℕ)(hi:i∈persistentHeadPorts):
    f.indices i=a.indices i:=by
  apply execute_keeps_index _ _ _ _ _ _ run
  simp only [persistentHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Log.Pack
end
