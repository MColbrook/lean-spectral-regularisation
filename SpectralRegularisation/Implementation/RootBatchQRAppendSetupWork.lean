module

public import SpectralRegularisation.Implementation.RootBatchQRCallPortsWork
public import SpectralRegularisation.Implementation.RootBatchQRQuantizedExtensionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def qrOrdinaryColumn (adj : Bool):ℕ:=if adj then 178161 else 178160
def qrPackedColumn (adj imag : Bool):ℕ:=qrMatrixPort adj (if imag then 1 else 0)
def qrPackedBias (adj imag : Bool):ℕ:=qrMatrixPort adj (if imag then 3 else 2)
def qrExtra (adj imag : Bool):ℕ:=if adj then qrPackedBias adj imag else qrPackedColumn adj imag
def qrActive (adj imag : Bool):ℕ:=if adj then qrPackedColumn adj imag else qrPackedBias adj imag
def qrAppendArgs (adj imag : Bool) : List Assignment:=[
  .literal 131074 0,.literal 131072 2,.literal 178001 1,.literal 178010 0,
  .add 131012 178102 131074,.add 131070 178100 131074,.add 178000 178100 131074,
  .add 131071 (qrOrdinaryColumn adj) (if imag then 178001 else 131074),.add 131073 31 131074,.add 178002 31 131074,
  .add 178003 178101 131074,.add 178004 (qrActive adj imag) 131074,.add 178006 (qrExtra adj imag) 131074]
def qrAppendReals : Program:=[.copy 131027 178100 1,.copy 131028 178101 2,.copy 131029 178102 3,
  .copy 178010 178101 4,.copy 178011 178102 5,.copy 178012 178144 6,.literal 178016 0 7,.literal 178018 1 8,.halt]
def qrAppendSetup (adj imag : Bool):=sequenceProgram (program (qrAppendArgs adj imag)) qrAppendReals
def qrAppendImage (a : MachineState) (adj imag : Bool):MachineState:=
  let c:=run (qrAppendArgs adj imag) a
  {c with pc:=0,registers:=Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update a.registers 131027 (a.registers 178100)) 131028 (a.registers 178101))
    131029 (a.registers 178102)) 178010 (a.registers 178101)) 178011 (a.registers 178102))
    178012 (a.registers 178144)) 178016 0) 178018 1}
theorem qr_append_setup (adj imag : Bool) (a : MachineState) (pc : a.pc=0) :
    ∃ f,execute (qrAppendSetup adj imag) 22 a=some f ∧ Halted (qrAppendSetup adj imag) f ∧
      {f with pc:=0}=qrAppendImage a adj imag:=by
  obtain ⟨go,h,_⟩:=program_correct (qrAppendArgs adj imag) a pc
  let c:={run (qrAppendArgs adj imag) a with pc:=0}
  let r:={qrAppendImage a adj imag with pc:=8}
  have ex : execute qrAppendReals 8 c=some r:=by simp [execute,step,qrAppendReals,r,qrAppendImage,c,run_reals]
  have hh : Halted qrAppendReals r:=rfl
  exact ⟨_,execute_sequence _ _ _ _ _ _ _ go h ex,halted_sequence _ _ _ hh,rfl⟩
end NLARootBatch.Packed
end
