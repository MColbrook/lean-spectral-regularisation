module

public import SpectralRegularisation.Implementation.RootBatchQRRebuildAtPrecisionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def qrSaveRank : Program:=[.indexLiteral 178216 0 1,.indexAdd 178170 178101 178216 2,.indexAdd 178215 178120 178216 3,.halt]
def qrRankSnapshot (a : MachineState):MachineState:=
  {a with pc:=3,indices:=Function.update (Function.update (Function.update a.indices 178216 0) 178170 (a.indices 178101)) 178215 (a.indices 178120)}
theorem qr_save_rank (a : MachineState) (pc : a.pc=0):
    execute qrSaveRank 3 a=some (qrRankSnapshot a) ∧ Halted qrSaveRank (qrRankSnapshot a):=by
  exact ⟨by simp [qrSaveRank,qrRankSnapshot,execute,step,pc],rfl⟩
def qrRestoreInput : Program:=[.indexAdd 178120 178215 178216 1,.halt]
def qrRestoredInput (a : MachineState):MachineState:={a with pc:=1,indices:=Function.update a.indices 178120 (a.indices 178215+a.indices 178216)}
theorem qr_restore_input (a : MachineState) (pc : a.pc=0):
    execute qrRestoreInput 1 a=some (qrRestoredInput a) ∧ Halted qrRestoreInput (qrRestoredInput a):=by
  exact ⟨by simp [qrRestoreInput,qrRestoredInput,execute,step,pc],rfl⟩
end NLARootBatch.Packed
end
