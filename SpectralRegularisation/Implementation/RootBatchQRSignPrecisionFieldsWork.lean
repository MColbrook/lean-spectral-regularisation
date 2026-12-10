module

public import SpectralRegularisation.Implementation.RootBatchQRParameterPowerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def signMeshBase : ℚ:=((2:ℚ)^8)⁻¹
def signShiftBase : ℚ:=(2:ℚ)^12
def signRadixBase : ℚ:=(2:ℚ)^26
theorem sign_mesh_power (b : ℕ) : ((signMeshBase:ℝ)^b)=groupMesh b:=by
  simp only [signMeshBase,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat,groupMesh,groupScale,Nat.cast_pow,Nat.cast_ofNat,inv_pow]
  congr 1;rw [←pow_mul,←pow_mul] <;> congr 1 <;> ring
theorem sign_shift_power (b : ℕ) : ((signShiftBase:ℝ)^b)=(groupMantissa b:ℝ):=by
  simp only [signShiftBase,Rat.cast_pow,Rat.cast_ofNat,groupMantissa,Nat.cast_pow,Nat.cast_ofNat,←pow_mul] <;> congr 1 <;> ring
theorem sign_radix_power (b : ℕ) : ((signRadixBase:ℝ)^b)=((2^(26*b):ℕ):ℝ):=by
  simp only [signRadixBase,Rat.cast_pow,Rat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,←pow_mul] <;> congr 1 <;> ring
def signPrecisionFields:=sequenceProgram (qrParameterPower (.inl signMeshBase) 178103 132730)
  (sequenceProgram (qrParameterPower (.inl signShiftBase) 178103 132731) (qrParameterPower (.inl signRadixBase) 178103 132732))
theorem sign_precision_fields (a : MachineState) (pc : a.pc=0) (b : ℕ) (bits : a.indices 178103=b) :
    ∃ f,execute signPrecisionFields (9*b+32) a=some f ∧ Halted signPrecisionFields f ∧
      f.registers 132730=groupMesh b ∧ f.registers 132731=(groupMantissa b:ℝ) ∧
      f.registers 132732=((2^(26*b):ℕ):ℝ) ∧ f.memory=a.memory ∧
      (∀ k,k<178210 → f.indices k=a.indices k) ∧
      ∀ k,k<178205 → k≠132730 → k≠132731 → k≠132732 → f.registers k=a.registers k:=by
  obtain ⟨g,ex,hh,mesh,mg,ig,rg⟩:=qr_parameter_power a pc (.inl signMeshBase) 178103 132730 (by decide)
  let c:={g with pc:=0}
  have cb : c.indices 178103=b:=(ig _ (by decide)).trans bits
  obtain ⟨h,ey,hy,sh,mh,ih,rh⟩:=qr_parameter_power c rfl (.inl signShiftBase) 178103 132731 (by decide)
  let d:={h with pc:=0}
  have db : d.indices 178103=b:=(ih _ (by decide)).trans cb
  obtain ⟨f,ez,hz,rad,mf,ifr,rf⟩:=qr_parameter_power d rfl (.inl signRadixBase) 178103 132732 (by decide)
  have mid:=execute_sequence _ _ _ _ _ _ _ ey hy ez
  have all:=execute_sequence _ _ _ _ _ _ _ ex hh mid
  rw [bits,cb,db] at all
  rw [show 3*b+10+1+(3*b+10+1+(3*b+10))=9*b+32 by omega] at all
  refine ⟨_,all,halted_sequence _ _ _ (halted_sequence _ _ _ hz),?_,?_,?_,mf.trans (mh.trans mg),
    fun k hk=>(ifr k hk).trans ((ih k hk).trans (ig k hk)),?_⟩
  · change f.registers 132730=_;have v : f.registers 132730=g.registers 132730:=(rf _ (by decide) (by decide)).trans (rh _ (by decide) (by decide))
    rw [v,mesh,bits];exact sign_mesh_power b
  · change f.registers 132731=_;rw [rf _ (by decide) (by decide)];change h.registers 132731=_;rw [sh,cb];exact sign_shift_power b
  · change f.registers 132732=_;rw [rad,db];exact sign_radix_power b
  · intro k hk e0 e1 e2;exact (rf k e2 hk).trans ((rh k e1 hk).trans (rg k e0 hk))
end NLARootBatch.Packed
end
