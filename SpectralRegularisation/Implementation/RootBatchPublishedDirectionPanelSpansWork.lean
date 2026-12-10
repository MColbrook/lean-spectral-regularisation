module

public import SpectralRegularisation.Implementation.RootBatchConfigurePublishedTargetScenesWork
public import SpectralRegularisation.Implementation.RootBatchCompletedTargetBufferSpansWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Gather
theorem true_direction_allocations {a f:MachineState} {n m:ℕ} (arena:TrueDirectionArenas a f n m) (ready:a.indices 177011+2≤a.indices 31)
    (scalar:f.indices 177011=a.indices 177011):
    (∀ side:Bool,f.indices 177011+2≤f.indices (directionPanel side)) ∧
    (∀ side:Bool,panelOffset (f.indices (directionPanel side)) n m≤f.indices 177027) ∧
    panelOffset (f.indices (directionPanel true)) n m≤f.indices (directionPanel false):=by
  have start:=arena.left
  have finish:=arena.right
  have top:=arena.frontier
  have saved:=arena.savedTop
  have order:rightBase n m=leftBase n m+2*n*m:=by unfold rightBase;ring
  have mul:2*(m*n)=2*n*m:=by ring
  refine ⟨?_,?_,?_⟩
  · intro side;cases side
    · change _≤f.indices 177000;rw [scalar,finish];omega
    · change _≤f.indices 177001;rw [scalar,start];omega
  · intro side;cases side
    · change f.indices 177000+2*(m*n)≤f.indices 177027;rw [finish,mul,saved,top]
    · change f.indices 177001+2*(m*n)≤f.indices 177027;rw [start,mul,saved,top,order];omega
  · change f.indices 177001+2*(m*n)≤f.indices 177000;rw [start,finish,order,mul];omega
end NLARootBatch.Packed
end
