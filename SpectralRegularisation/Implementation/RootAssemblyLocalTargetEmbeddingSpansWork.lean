module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSideRowIntervalsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSideBanksWork
public import SpectralRegularisation.Implementation.RootBatchWidenOneMomentSideWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation
open NLARootBatch.MomentEmbed
theorem embedding_spans (side:Bool)(n m C G:ℕ)(a:MachineState)
    (co:a.indices (targetCoefficientsPort side)=C)(gr:a.indices (targetGramPort side)=G)
    (space:targetCBase C m n≤G)(live:targetGBase G m n≤a.indices 31)(head:a.indices (headPort side)+n≤a.indices 31):
    TailSpans side n m a:=by
  have p:a.indices (187530+planeOffset side)=C:=by cases side <;>exact co
  have q:a.indices (187531+planeOffset side)=G:=by cases side <;>exact gr
  refine ⟨?_,?_,head⟩
  · rw [p];have room:G≤targetGBase G m n:=by unfold targetGBase;omega
    exact space.trans (room.trans live)
  · rw [q];simpa only [targetGBase,Nat.mul_assoc] using live
end NLARootBatch.LocalTarget
end
