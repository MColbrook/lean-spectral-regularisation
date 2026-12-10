module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetPermanentQueryPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.LocalTarget
def publicationTargetPorts (side:Bool):List ℕ:=permanentTargetPorts side ++ [193270,193271,193272,193273,193274,193275,193276,193277]
theorem publication_query_ports (side:Bool)(i:ℕ)(h:i∈publicationTargetPorts side):sideAllocationKept side i ∧ traversalIndex side i:=by
  rcases List.mem_append.mp h with old|new
  · exact permanent_query_ports side i old
  · have yes:∀j∈[193270,193271,193272,193273,193274,193275,193276,193277],sideAllocationKept side j ∧ traversalIndex side j:=by cases side <;>decide +kernel
    exact yes i new
end NLARootBatch.LocalTarget
end
