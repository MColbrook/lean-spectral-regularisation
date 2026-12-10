module

public import SpectralRegularisation.Implementation.RootBatchQRGuardSource114352Work
public import SpectralRegularisation.Implementation.RootBatchQRGuardSource114003Work
public import SpectralRegularisation.Implementation.RootBatchQRGuardSource120002Work
public import SpectralRegularisation.Implementation.RootBatchQRGuardSource120003Work
public import SpectralRegularisation.Implementation.RootBatchQRGuardSource120004Work

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation

theorem qr_prepare_source_frame {N j b B t : ℕ} {a f : MachineState} {Q : Matrix (Fin N) (Fin j) ℂ} {R : Matrix (Fin j) (Fin j) ℂ}
    (run : execute qrPrepareBank t a=some f) (ready : QRPreparedBank a f b B Q R) (place : QRPlanePlacement a N B) :
    f.indices 114352=a.indices 114352 ∧ f.indices 114003=a.indices 114003 ∧ f.indices 120002=a.indices 120002 ∧
    f.indices 120003=a.indices 120003 ∧ f.indices 120004=a.indices 120004 ∧
    ∀ x,x<B → f.memory x=a.memory x:=by
  refine ⟨qr_prepare_preserves_114352 run,qr_prepare_preserves_114003 run,qr_prepare_preserves_120002 run,
    qr_prepare_preserves_120003 run,qr_prepare_preserves_120004 run,?_⟩
  intro x hx;have room:=place.room;apply ready.memory x (by omega) (Or.inl hx)
end NLARootBatch.Packed
end
