module

public import SpectralRegularisation.Implementation.RootBatchGrowingSourceQueryPortsWork
public import SpectralRegularisation.Implementation.RootAssemblyExecutedGrowingSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 24576
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLARootBatch.FactoredPerturbation
def growingReferencePorts:List ℕ:=[91010,118000,120001,120002,120003,120004,130800,130802,130803,130804,131141,131202,180000]
theorem growing_source_reference_ports {a f:MachineState}{t:ℕ}(run:execute growingSourceProgram t a=some f):
    ∀k,k∈growingReferencePorts → f.indices k=a.indices k:=by
  intro k hk;apply execute_keeps_index _ _ _ _ _ _ run
  simp only [growingReferencePorts,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Log.Pack
end
