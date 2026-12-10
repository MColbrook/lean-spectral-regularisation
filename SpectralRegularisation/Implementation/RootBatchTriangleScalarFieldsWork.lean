module

public import SpectralRegularisation.Implementation.RootBatchQRParameterPowerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLARootBatch.Packed NLARealRegisterFrames

def triangleMeshBase : ℚ := ((2:ℚ)^8)⁻¹
def triangleShiftBase : ℚ := (2:ℚ)^12
def triangleRadixBase : ℚ := (2:ℚ)^26

theorem triangle_mesh_power (b : ℕ) : (triangleMeshBase:ℝ)^b = groupMesh b := by
  simp only [triangleMeshBase,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat,groupMesh,groupScale,
    Nat.cast_pow,Nat.cast_ofNat,inv_pow,←pow_mul,Nat.mul_comm]

theorem triangle_shift_power (b : ℕ) : (triangleShiftBase:ℝ)^b = (groupMantissa b:ℝ) := by
  simp only [triangleShiftBase,Rat.cast_pow,Rat.cast_ofNat,groupMantissa,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]

theorem triangle_radix_power (b : ℕ) : (triangleRadixBase:ℝ)^b = ((2^(26*b):ℕ):ℝ) := by
  simp only [triangleRadixBase,Rat.cast_pow,Rat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]

def triangleScalarSetup : List Assignment := [
  .literal 132619 0,.add 132620 132702 132619,.literal 132618 26,.mul 132702 132620 132618]
def triangleScalarPowers : Program :=
  sequenceProgram (qrParameterPower (.inl triangleMeshBase) 132620 132730)
    (sequenceProgram (qrParameterPower (.inl triangleShiftBase) 132620 132731)
      (sequenceProgram (qrParameterPower (.inl triangleRadixBase) 132620 132732)
        (qrParameterPower (.inr 132732) 132810 132817)))
def installTriangleScalars := sequenceProgram (program triangleScalarSetup) triangleScalarPowers

/-- Reuse the checked parameterized scalar-power program for mesh, shift,
radix and radix^height. All these are computed from actual decoded b/height. -/
theorem install_triangle_scalars (a : MachineState) (pc : a.pc = 0) (b d : ℕ)
    (rawBits : a.indices 132702 = b) (height : a.indices 132810 = d) :
    ∃ f, execute installTriangleScalars (9*b+3*d+48) a = some f ∧ Halted installTriangleScalars f ∧
      f.indices 132702 = 26*b ∧ f.registers 132730 = groupMesh b ∧
      f.registers 132731 = (groupMantissa b:ℝ) ∧ f.registers 132732 = ((2^(26*b):ℕ):ℝ) ∧
      f.registers 132817 = ((2^(26*b):ℕ):ℝ)^d ∧ f.memory = a.memory ∧
      (∀ k, k < 178210 → k ∉ triangleScalarSetup.map destination → f.indices k = a.indices k) ∧
      (∀ k, k < 178205 → k ∉ [132730,132731,132732,132817] → f.registers k = a.registers k) ∧
      (∀ k, 178214 ≤ k → f.indices k = a.indices k) ∧
      (∀ k, 178207 ≤ k → f.registers k = a.registers k) := by
  obtain ⟨initial,initialHalt,_⟩ := program_correct triangleScalarSetup a pc
  let s := {run triangleScalarSetup a with pc := 0}
  have saved : s.indices 132620 = b := by simp [s,run,triangleScalarSetup,applyAssignment,destination,value,rawBits]
  have packedBits : s.indices 132702 = 26*b := by simp [s,run,triangleScalarSetup,applyAssignment,destination,value,rawBits,Nat.mul_comm]
  have rows : s.indices 132810 = d := by simp [s,run,triangleScalarSetup,applyAssignment,destination,value,height]
  obtain ⟨g,e1,h1,mesh,m1,i1,r1⟩ := qr_parameter_power s rfl (.inl triangleMeshBase) 132620 132730 (by decide)
  let g0 := {g with pc := 0}
  have gb : g0.indices 132620 = b := (i1 _ (by decide)).trans saved
  obtain ⟨h,e2,h2,shift,m2,i2,r2⟩ := qr_parameter_power g0 rfl (.inl triangleShiftBase) 132620 132731 (by decide)
  let h0 := {h with pc := 0}
  have hb : h0.indices 132620 = b := (i2 _ (by decide)).trans gb
  obtain ⟨v,e3,h3,radix,m3,i3,r3⟩ := qr_parameter_power h0 rfl (.inl triangleRadixBase) 132620 132732 (by decide)
  let v0 := {v with pc := 0}
  have vd : v0.indices 132810 = d := (i3 _ (by decide)).trans ((i2 _ (by decide)).trans ((i1 _ (by decide)).trans rows))
  have actualRadix : v0.registers 132732 = ((2^(26*b):ℕ):ℝ) := by
    exact radix.trans (by rw [hb]; exact triangle_radix_power b)
  obtain ⟨f,e4,h4,place,m4,i4,r4⟩ := qr_parameter_power v0 rfl (.inr 132732) 132810 132817 (by decide)
  have tailRun := execute_sequence _ _ _ _ _ _ _ e3 h3 e4
  have middleRun := execute_sequence _ _ _ _ _ _ _ e2 h2 tailRun
  have powerRun := execute_sequence _ _ _ _ _ _ _ e1 h1 middleRun
  have allRun := execute_sequence _ _ _ _ _ _ _ initial initialHalt powerRun
  rw [saved,gb,hb,vd] at allRun
  have arithmetic : 4+1+(3*b+10+1+(3*b+10+1+(3*b+10+1+(3*d+10)))) = 9*b+3*d+48 := by omega
  change execute installTriangleScalars (4+1+(3*b+10+1+(3*b+10+1+(3*b+10+1+(3*d+10))))) a = _ at allRun
  rw [arithmetic] at allRun
  refine ⟨_,allRun,halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ h4))),?_,?_,?_,?_,?_,m4.trans (m3.trans (m2.trans (m1.trans (run_memory _ _)))),?_,?_,?_,?_⟩
  · exact (i4 _ (by decide)).trans ((i3 _ (by decide)).trans ((i2 _ (by decide)).trans ((i1 _ (by decide)).trans packedBits)))
  · change f.registers 132730 = groupMesh b
    have keep : f.registers 132730 = g.registers 132730 :=
      (r4 _ (by decide) (by decide)).trans ((r3 _ (by decide) (by decide)).trans (r2 _ (by decide) (by decide)))
    rw [keep,mesh,saved]
    exact triangle_mesh_power b
  · change f.registers 132731 = (groupMantissa b:ℝ)
    have keep : f.registers 132731 = h.registers 132731 :=
      (r4 _ (by decide) (by decide)).trans (r3 _ (by decide) (by decide))
    rw [keep,shift,gb]
    exact triangle_shift_power b
  · exact (r4 _ (by decide) (by decide)).trans actualRadix
  · change f.registers 132817 = ((2^(26*b):ℕ):ℝ)^d
    simpa only [qrBaseValue,actualRadix,vd] using place
  · intro k low outside
    apply (i4 k low).trans
    apply (i3 k low).trans
    apply (i2 k low).trans
    apply (i1 k low).trans
    change (run triangleScalarSetup a).indices k = a.indices k
    apply run_index_outside
    intro q member equal
    exact outside (List.mem_map.mpr ⟨q,member,equal.symm⟩)
  · intro k low outside
    have nm : k ≠ 132730 := by intro eq; subst k; exact outside (by simp)
    have ns : k ≠ 132731 := by intro eq; subst k; exact outside (by simp)
    have nr : k ≠ 132732 := by intro eq; subst k; exact outside (by simp)
    have np : k ≠ 132817 := by intro eq; subst k; exact outside (by simp)
    exact (r4 k np low).trans ((r3 k nr low).trans ((r2 k ns low).trans
      ((r1 k nm low).trans (congrFun (run_reals triangleScalarSetup a) k))))
  · intro k high
    exact execute_keeps_large_indices installTriangleScalars 178214 _ a _
      (by unfold programIndexWritesBelow; decide +kernel) allRun k high
  · intro k high
    exact execute_keeps_large_reals installTriangleScalars 178207 _ a _
      (by unfold programRealWritesBelow; decide +kernel) allRun k high

end NLARootBatch.TriangularPreparation
end



