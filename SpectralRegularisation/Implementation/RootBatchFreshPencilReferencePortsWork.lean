module

public import SpectralRegularisation.Implementation.RootBatchLogRootAlignedSourceWork
public import SpectralRegularisation.Implementation.RootBatchRoutedTargetFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation
def pencilReferencePorts:List ℕ:=[91010,118000,120001,120002,120003,120004,131141,131202,181210,181211,181212,181213]
theorem pencil_reference_ports {a f:MachineState}{t:ℕ}(run:execute readyFactors t a=some f):
    ∀ k,k∈pencilReferencePorts → f.indices k=a.indices k:=by
  intro k hk;apply execute_keeps_index _ _ _ _ _ _ run
  simp only [pencilReferencePorts,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> unfold programKeepsIndex <;> decide +kernel
theorem pencil_workspace (N H B F:ℕ)(source:recordBase N B H≤F):
    let a:=arenaOf N H B F source
    a.R+2*N*H=F+2+4*N+2*H+2*H^2+6*N*H:=by
  dsimp [arenaOf];ring
end NLARootBatch.Log.Pack
end
