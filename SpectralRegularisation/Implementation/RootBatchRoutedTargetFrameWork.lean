module

public import SpectralRegularisation.Implementation.RootBatchRetainActualTargetScaleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode
def panelRowAddress (a:MachineState) (side:Bool) (w:ℕ):ℕ:=a.indices (sourcePort side 177018)+2*(a.indices 143010*w)
def targetProtectedPorts:List ℕ:=[31,125,140,107700,113711,113712,143010,177003,177004,177010,177011,177012,177013,177014,177015,177016,177017,177018,177019,184200,184205,184207,184208,184209,184210,184211]
theorem route_target_frame (a:MachineState) (pc:a.pc=0) (side:Bool):
    let c:={run (routeTargetNormArgs side) a with pc:=0}
    c.memory=a.memory ∧ ∀ k,k∈targetProtectedPorts → c.indices k=a.indices k:=by
  intro c
  refine ⟨run_memory _ _,?_⟩
  intro k hk
  obtain ⟨_,_,_,_,_,_,_,ix⟩:=target_norm_route a pc side
  apply ix
  all_goals cases side <;> simp only [targetProtectedPorts,List.mem_cons,List.not_mem_nil,or_false] at hk <;> first | decide | omega | simp [selectedPanel];omega
def routedAndSavedTarget (side:Bool):=NLABalancedRecoveryStageSequence.sequenceProgram (program (routeTargetNormArgs side)) (gatherAndSaveTarget side)
theorem routed_target_port_frame {a f:MachineState} {t:ℕ} {side:Bool} (go:execute (routedAndSavedTarget side) t a=some f):
    ∀ k,k∈targetProtectedPorts → f.indices k=a.indices k:=by
  intro k hk;apply execute_keeps_index _ _ _ _ _ _ go
  simp only [targetProtectedPorts,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> cases side <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Packed
end
