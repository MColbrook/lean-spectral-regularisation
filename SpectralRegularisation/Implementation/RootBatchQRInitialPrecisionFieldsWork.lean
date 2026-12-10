module

public import SpectralRegularisation.Implementation.RootBatchQRParameterPowerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def qrMeshBase : ℚ:=((2:ℚ)^64)⁻¹
def qrShiftBase : ℚ:=(2:ℚ)^96
def qrRadixBase : ℚ:=(2:ℚ)^208
theorem qr_mesh_power (b : ℕ) : ((qrMeshBase:ℝ)^b)=groupMesh (8*b):=by
  simp only [qrMeshBase,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat,groupMesh,groupScale,Nat.cast_pow,Nat.cast_ofNat,inv_pow]
  congr 1;rw [←pow_mul,←pow_mul];congr 1;ring
theorem qr_shift_power (b : ℕ) : ((qrShiftBase:ℝ)^b)=(groupMantissa (8*b):ℝ):=by
  simp only [qrShiftBase,Rat.cast_pow,Rat.cast_ofNat,groupMantissa,Nat.cast_pow,Nat.cast_ofNat,←pow_mul];congr 1;ring
theorem qr_radix_power (b : ℕ) : ((qrRadixBase:ℝ)^b)=((2^(26*(8*b)):ℕ):ℝ):=by
  simp only [qrRadixBase,Rat.cast_pow,Rat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,←pow_mul];congr 1;ring
def qrPrecisionFields:=sequenceProgram (qrParameterPower (.inl qrMeshBase) 178103 178100)
  (sequenceProgram (qrParameterPower (.inl qrShiftBase) 178103 178101) (qrParameterPower (.inl qrRadixBase) 178103 178102))
theorem qr_precision_fields (a : MachineState) (pc : a.pc=0) (b : ℕ) (bits : a.indices 178103=b) :
    ∃ f,execute qrPrecisionFields (9*b+32) a=some f ∧ Halted qrPrecisionFields f ∧
      f.registers 178100=groupMesh (8*b) ∧ f.registers 178101=(groupMantissa (8*b):ℝ) ∧
      f.registers 178102=((2^(26*(8*b)):ℕ):ℝ) ∧ f.memory=a.memory ∧
      (∀ k,k<178210 → f.indices k=a.indices k) ∧
      ∀ k,k<178205 → k≠178100 → k≠178101 → k≠178102 → f.registers k=a.registers k:=by
  obtain ⟨g,ex,hh,mesh,mg,ig,rg⟩:=qr_parameter_power a pc (.inl qrMeshBase) 178103 178100 (by decide)
  let c:={g with pc:=0}
  have cb : c.indices 178103=b:=(ig _ (by decide)).trans bits
  obtain ⟨h,ey,hy,sh,mh,ih,rh⟩:=qr_parameter_power c rfl (.inl qrShiftBase) 178103 178101 (by decide)
  let d:={h with pc:=0}
  have db : d.indices 178103=b:=(ih _ (by decide)).trans cb
  obtain ⟨f,ez,hz,rad,mf,ifr,rf⟩:=qr_parameter_power d rfl (.inl qrRadixBase) 178103 178102 (by decide)
  have mid:=execute_sequence _ _ _ _ _ _ _ ey hy ez
  have all:=execute_sequence _ _ _ _ _ _ _ ex hh mid
  rw [bits,cb,db] at all
  rw [show 3*b+10+1+(3*b+10+1+(3*b+10))=9*b+32 by omega] at all
  refine ⟨_,all,halted_sequence _ _ _ (halted_sequence _ _ _ hz),?_,?_,?_,mf.trans (mh.trans mg),
    fun k hk=>(ifr k hk).trans ((ih k hk).trans (ig k hk)),?_⟩
  · change f.registers 178100=_;have v : f.registers 178100=g.registers 178100:=(rf _ (by decide) (by decide)).trans (rh _ (by decide) (by decide))
    rw [v,mesh,bits];exact qr_mesh_power b
  · change f.registers 178101=_;rw [rf _ (by decide) (by decide)];change h.registers 178101=_;rw [sh,cb];exact qr_shift_power b
  · change f.registers 178102=_;rw [rad,db];exact qr_radix_power b
  · intro k hk e0 e1 e2;exact (rf k e2 hk).trans ((rh k e1 hk).trans (rg k e0 hk))
end NLARootBatch.Packed
end
