module

public import SpectralRegularisation.Implementation.RootBatchQRAppendSetupWork
public import SpectralRegularisation.Implementation.RootBatchMatrixPlaneSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient
structure QRAppendPorts (a c : MachineState) (adj imag : Bool) : Prop where
  zero : c.indices 131074=0
  bits : c.indices 131012=a.indices 178102
  num : c.indices 131070=a.indices 178100
  source : c.indices 131071=a.indices (qrOrdinaryColumn adj)+(if imag then 1 else 0)
  stride : c.indices 131072=2
  top : c.indices 131073=a.indices 31
  start : c.indices 178010=0
  dim : c.indices 178000=a.indices 178100
  unit : c.indices 178001=1
  rank : c.indices 178003=a.indices 178101
  bind : c.indices 178002=a.indices 31
  active : c.indices 178004=a.indices (qrActive adj imag)
  extra : c.indices 178006=a.indices (qrExtra adj imag)
  mesh : c.registers 131027=a.registers 178100
  limit : c.registers 131028=a.registers 178101
  radix : c.registers 131029=a.registers 178102
  hword : c.registers 178010=a.registers 178101
  dword : c.registers 178011=a.registers 178102
  power : c.registers 178012=a.registers 178144
  acc : c.registers 178016=0
  place : c.registers 178018=1
  memory : c.memory=a.memory
theorem qr_append_ports (a : MachineState) (adj imag : Bool):QRAppendPorts a (qrAppendImage a adj imag) adj imag:=by
  cases adj <;> cases imag <;> constructor <;> simp [qrAppendImage,qrAppendArgs,qrOrdinaryColumn,qrExtra,qrActive,qrMatrixPort,
    qrPackedColumn,qrPackedBias,run,applyAssignment,destination,value]
theorem QRAppendPorts.word {a c : MachineState} {adj imag : Bool} (cfg : QRAppendPorts a c adj imag) (i : ℕ) :
    QuantArray.atWord c i=complexPlane imag (complexWord a.memory (a.indices (qrOrdinaryColumn adj)+2*i)):=by
  unfold QuantArray.atWord;rw [cfg.source,cfg.stride,cfg.memory]
  cases imag
  · simp [complexPlane,complexWord,Nat.mul_comm]
  · change a.memory (a.indices (qrOrdinaryColumn adj)+1+i*2)=a.memory (a.indices (qrOrdinaryColumn adj)+2*i+1)
    congr 1;omega
end NLARootBatch.Packed
end
