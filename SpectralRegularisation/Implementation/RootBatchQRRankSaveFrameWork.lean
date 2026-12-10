module

public import SpectralRegularisation.Implementation.RootBatchQRSaveRankWork
public import SpectralRegularisation.Implementation.RootBatchQRMatchedBankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

theorem qr_save_frame (a : MachineState):QRTableFrame a (qrRankSnapshot a):=by
  refine ⟨by simp [qrRankSnapshot],fun _ _=>rfl,?_,fun _ _=>rfl⟩
  intro k lo hi _ _;simp only [qrRankSnapshot,Function.update_of_ne (show k≠178215 by omega),
    Function.update_of_ne (show k≠178170 by omega),Function.update_of_ne (show k≠178216 by omega)]

theorem qr_restore_frame (a : MachineState):QRTableFrame a (qrRestoredInput a):=by
  refine ⟨by simp [qrRestoredInput],fun _ _=>rfl,?_,fun _ _=>rfl⟩
  intro k lo hi ne _;simp only [qrRestoredInput,Function.update_of_ne ne]

theorem MatchedQRBank.transport {N j b : ℕ} {a f : MachineState} {Q : Matrix (Fin N) (Fin j) ℂ}
    (bank : MatchedQRBank a b Q) (fr : QRTableFrame a f) : MatchedQRBank f b Q:=by
  obtain ⟨mat,live,pr,ad⟩:=bank
  exact ⟨mat,fun adj=>(live adj).transport fr,pr,ad⟩

theorem QRPlanePlacement.transport {N B : ℕ} {a f : MachineState} (h : QRPlanePlacement a N B) (fr : QRTableFrame a f):QRPlanePlacement f N B:=by
  refine ⟨?_,h.room.trans fr.frontier⟩;intro x y z;rw [←h.pointers x y z]
  apply fr.indices <;> cases x <;> cases y <;> cases z <;> decide

end NLARootBatch.Packed
end
