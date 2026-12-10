module

public import SpectralRegularisation.Implementation.RootBatchWidenOrientedMomentRowWork
public import SpectralRegularisation.Implementation.RootBatchWidenWordBlocksWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation
def physicalRowValue (mode:RowKind)(a:MachineState)(j:ℕ):ℂ:=match j with
 | 0=>(headerValue mode (a.memory (a.indices 187512+a.indices 187516)):ℝ)
 | k+1=>if k<copyCount mode (a.indices 187500) then memWord a.memory (rowSource mode a) k else 0
theorem RowWritten.block {mode:RowKind}{a b:MachineState}(h:RowWritten mode a b):
    WordBlock a.memory b.memory (rowOutput mode a) (a.indices 187500+1) (physicalRowValue mode a):=by
  refine ⟨h.frame,?_⟩
  intro j hj;cases j with
  | zero => exact h.header
  | succ k => exact h.tail k (by omega)
def rowKeeps (k:ℕ):Prop:=34≤k ∧ k∉[187501,187502,187503,187505,187506]
def realKeeps (k:ℕ):Prop:=5<k ∧ k≠187504
end NLARootBatch.MomentEmbed
end
