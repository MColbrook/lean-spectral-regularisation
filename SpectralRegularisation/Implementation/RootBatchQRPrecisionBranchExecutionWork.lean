module

public import SpectralRegularisation.Implementation.RootBatchQRPrecisionGuardWork
public import SpectralRegularisation.Implementation.RootBatchQRRankSaveFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

theorem qr_precision_guard_frame (a : MachineState) : QRTableFrame a (qrCheckedPrecision a):=by
  refine ⟨by simp [qrCheckedPrecision],fun _ _=>rfl,?_,fun _ _=>rfl⟩
  intro k lo hi _ _;simp only [qrCheckedPrecision,Function.update_of_ne (show k≠178207 by omega),
    Function.update_of_ne (show k≠178208 by omega),Function.update_of_ne (show k≠178209 by omega)]

theorem execute_qr_precision_branch (body : Program) (a f : MachineState) (pc : a.pc=0) (needed : qrNeedRebuild a)
    (u : ℕ) (ex : execute body u (qrCheckedPrecision a)=some f) (hh : Halted body f):
    ∃ t,execute (qrPrecisionDispatch body) t a=some (relocateState 6 f) ∧ Halted (qrPrecisionDispatch body) (relocateState 6 f) ∧ t≤u+6:=by
  obtain ⟨v,brief,guard⟩:=(qr_guard_paths body a pc).1 needed
  have inside:=embedProgram_execute (qrPrecisionGuard body) body [.halt] .halt u (qrCheckedPrecision a) f ex
  change execute (qrPrecisionDispatch body) u (relocateState 6 (qrCheckedPrecision a))=some (relocateState 6 f) at inside
  have stop:=embedProgram_halt_target (qrPrecisionGuard body) body [.halt] .halt f hh
  refine ⟨v+u,?_,stop,by omega⟩
  rw [execute_add,guard,Option.bind_some,inside]

end NLARootBatch.Packed
end
