module

public import SpectralRegularisation.Implementation.RootAssemblyMomentContractLowCofactorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 35000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode
def contractSourcePorts:List ℕ:=[132780,132853,132854,180000,181231,185150,185151,186203,186215,186230,186231]
theorem contract_source_ports (side:Bool) {s f:MachineState} {t:ℕ} (go:execute (contractLowCofactors side) t s=some f):
    ∀ i∈contractSourcePorts,f.indices i=s.indices i:=by
  have ok:∀ i∈contractSourcePorts,programKeepsIndex (contractLowCofactors side) i:=by
    cases side <;>unfold contractSourcePorts <;>simp only [List.mem_cons,List.not_mem_nil,or_false]
    all_goals intro i hi;rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold programKeepsIndex <;>decide +kernel
  intro i hi;exact execute_keeps_index _ _ _ _ _ (ok i hi) go
end NLARootBatch.MomentConstruction
end
