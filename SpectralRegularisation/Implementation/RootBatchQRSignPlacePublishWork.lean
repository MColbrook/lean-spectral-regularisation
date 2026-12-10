module

public import SpectralRegularisation.Implementation.RootBatchQRSignTablePublishWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPowerFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def signPlaceAndPublish:=sequenceProgram (qrParameterPower (.inr 132732) 132852 179002) signPublish

theorem place_sign_table (a : MachineState) (pc : a.pc=0) (side : Bool) (n m b : ℕ) (z : ℕ→ℕ→ℂ)
    (height : a.indices 132852=m) (wid : a.indices 132853=n) (kb : a.indices 132702=26*b)
    (sh : a.registers 132731=(groupMantissa b:ℝ)) (rd : a.registers 132732=((2^(26*b):ℕ):ℝ)) (mesh : a.registers 132730=groupMesh b)
    (sc : a.registers 179030=signMatrixScale b side)
    (budget : (2*n)^4≤2^b) (size : ∀ i<m,∀ j<n,‖z i j‖≤signMatrixScale b side)
    (tab : ∀ p,Resident (26*b) m n (groupMantissa b:ℤ) (fun i j=>signMatrixDigit b side (complexPlane p (z i j)))
      (a.indices (planeColumn p)) (a.indices (planeBias p)) a.memory)
    (live : ∀ p,a.indices (planeColumn p)+n≤a.indices 31 ∧ a.indices (planeBias p)+m≤a.indices 31) :
    ∃ f,execute signPlaceAndPublish (3*m+24) a=some f ∧ Halted signPlaceAndPublish f ∧ SignedCoordinateTable f side n m b z ∧
      f.memory=a.memory ∧ f.indices 179009=a.indices 31 ∧ f.indices 31=a.indices 31:=by
  obtain ⟨g,go,hg,power,mem,ix,re⟩:=sign_parameter_power_frame a pc (.inr 132732) 132852 179002 (by decide)
  let c:={g with pc:=0}
  have cfg : c.registers 179002=((2^(26*b):ℕ):ℝ)^m:=by change g.registers 179002=_;rw [power,height];simp [qrBaseValue,rd]
  have col (p : Bool) : c.indices (planeColumn p)=a.indices (planeColumn p):=ix _ (by cases p <;> decide)
  have bias (p : Bool) : c.indices (planeBias p)=a.indices (planeBias p):=ix _ (by cases p <;> decide)
  have front : c.indices 31=a.indices 31:=ix _ (by decide)
  have cm : c.memory=a.memory:=mem
  obtain ⟨f,ex,hh,built,mem',ptr,cap⟩:=publish_sign_table c rfl side n m b z
    ((ix _ (by decide)).trans height) ((ix _ (by decide)).trans wid) ((ix _ (by decide)).trans kb)
    ((re _ (by decide) (by decide)).trans sh) ((re _ (by decide) (by decide)).trans rd)
    ((re _ (by decide) (by decide)).trans mesh) ((re _ (by decide) (by decide)).trans sc)
    cfg budget size (by intro p;rw [col,bias,cm];exact tab p) (by intro p;rw [col,bias,front];exact live p)
  rw [height] at go
  have both:=execute_sequence _ _ _ _ _ _ _ go hg ex
  rw [show 3*m+10+1+13=3*m+24 by omega] at both
  exact ⟨_,both,halted_sequence _ _ _ hh,⟨built.dim,built.size,built.bits,built.shift,built.radix,built.place,built.mesh,built.budget,built.amplitude,built.cols,built.biases,built.resident⟩,
    mem'.trans cm,ptr.trans front,cap.trans front⟩
end NLARootBatch.Packed
end
