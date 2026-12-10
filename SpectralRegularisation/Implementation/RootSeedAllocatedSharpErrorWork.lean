module

public import SpectralRegularisation.Implementation.RootSeedCoefficientDataWork
public import SpectralRegularisation.Implementation.RootSeedBasisErrorWork

@[expose] public section

/-! A sharper B0-to-original-input estimate through actual allocation.
This reuses the checked clipping and trace-norm calculation from
RootSeedBasisErrorWork, with abstract state transfers before concrete SSA
captures are substituted. No instruction or tolerance is changed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedAllocatedSharpError
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootSeedKrylovWordBridge NLARootSeedInitializedMachine
  NLARootSeedHessenbergPair NLARootSeedCoefficientMatrixMachine
open scoped Matrix.Norms.L2Operator

theorem basis_error_32 {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedBasisMachine.Output q R s f pairs) (hd : 0 < s.registers 89) :
    ‖matrixWords (s.indices 0) (f.indices 23) f.memory-inputMatrix s‖ < s.registers 89/32 := by
  have hNormL := h.left_norm
  have hNormR := h.right_norm
  have hClip : ‖reducedH s pairs-traceLeft pairs*inputMatrix s*traceRight pairs‖ ≤ s.registers 89/64 := by
    have hc := NLARootSeedClipping.clippedH_correction_norm_le
      (traceLeft pairs*inputMatrix s*traceRight pairs) (s.registers 89/128)
      (div_nonneg hd.le (by norm_num))
    simpa only [reducedH,show 2*(s.registers 89/128)=s.registers 89/64 by ring] using hc
  rw [h.bbase,h.perturbation,NLARootSeedBasisMachine.conjugation_error_identity _ _ _ _ h.transform_right_inverse]
  calc
    _ ≤ (‖traceRight pairs‖*‖reducedH s pairs-traceLeft pairs*inputMatrix s*traceRight pairs‖)*‖traceLeft pairs‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ((100:ℝ)/99)*(s.registers 89/64)*1 := by gcongr
    _ < s.registers 89/32 := by nlinarith

theorem resize_error_32 (m n original output : ℕ) (hmn : m=n)
    (inputMemory outputMemory : ℕ → ℝ) (delta : ℝ)
    (h : ‖matrixWords m output outputMemory-matrixWords m original inputMemory‖ < delta/32) :
    ‖matrixWords n output outputMemory-matrixWords n original inputMemory‖ < delta/32 := by
  subst n
  exact h

theorem basis_error_transfer {q R : ℕ} {s t f : MachineState}
    {pairs : List (CMatrix (t.indices 0) × CMatrix (t.indices 0))}
    (h : NLARootSeedBasisMachine.Output q R t f pairs)
    (h0 : t.indices 0=s.indices 0) (h15 : t.indices 15=s.indices 15)
    (hm : t.memory=s.memory) (hd : t.registers 89=s.registers 89) (hDelta : 0 < s.registers 89) :
    ‖matrixWords (s.indices 0) (f.indices 23) f.memory-inputMatrix s‖ < s.registers 89/32 := by
  have hError := basis_error_32 h (by rw [hd];exact hDelta)
  apply resize_error_32 (t.indices 0) (s.indices 0) (s.indices 15) (f.indices 23) h0 s.memory f.memory (s.registers 89)
  simpa only [inputMatrix,h15,hm,hd] using hError

theorem characteristic_error_32 {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedCharacteristicMachine.Output q R s f pairs) (hDelta : 0 < s.registers 89) :
    ‖matrixWords (s.indices 0) (f.indices 23) f.memory-inputMatrix s‖ < s.registers 89/32 := by
  apply basis_error_transfer (s:=s) h.seed
  · exact NLARootSeedCharacteristicMachine.capture_low s 0 (by decide)
  · exact NLARootSeedCharacteristicMachine.capture_low s 15 (by decide)
  · exact run_memory _ s
  · exact congrFun (run_reals NLARootSeedCharacteristicMachine.captureAssignments s) 89
  · exact hDelta

theorem characteristic_error_transfer {q R : ℕ} {s t f : MachineState}
    {pairs : List (CMatrix (t.indices 0) × CMatrix (t.indices 0))}
    (h : NLARootSeedCharacteristicMachine.Output q R t f pairs)
    (h0 : t.indices 0=s.indices 0) (h15 : t.indices 15=s.indices 15)
    (hm : t.memory=s.memory) (hd : t.registers 89=s.registers 89) (hDelta : 0 < s.registers 89) :
    ‖matrixWords (s.indices 0) (f.indices 23) f.memory-inputMatrix s‖ < s.registers 89/32 := by
  have hError := characteristic_error_32 h (by rw [hd];exact hDelta)
  apply resize_error_32 (t.indices 0) (s.indices 0) (s.indices 15) (f.indices 23) h0 s.memory f.memory (s.registers 89)
  simpa only [inputMatrix,h15,hm,hd] using hError

theorem allocated_error_32 {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedAllocatedMachine.Output q R s f pairs) (hDelta : 0 < s.registers 89) :
    ‖matrixWords (s.indices 0) (f.indices 23) f.memory-inputMatrix s‖ < s.registers 89/32 := by
  apply characteristic_error_transfer (s:=s) h.characteristic
  · exact (NLARootSeedAllocatedMachine.allocator_values s).1
  · exact (NLARootSeedAllocatedMachine.allocator_values s).2.1
  · exact run_memory _ s
  · exact congrFun (run_reals NLARootSeedAllocatedMachine.allocatorAssignments s) 89
  · exact hDelta

theorem coefficient_allocated_error_32 {q R : ℕ} {s f : MachineState}
    (h : NLARootSeedCoefficientAllocatedMachine.Output q R s f)
    (hn : 2 ≤ s.indices 0) (hDelta : 0 < s.registers 89) :
    ‖matrixWords (s.indices 0) (f.indices 23) f.memory-inputMatrix s‖ < s.registers 89/32 := by
  rcases h.stage_witness with ⟨mid,pairs,hMid,hC⟩
  have hError := allocated_error_32 hMid hDelta
  have hB := hC.matrix_preserved (s.indices 0) (mid.indices 23) (allocated_bbase_before_reverse hMid hn)
  rw [hC.bbase,hB]
  exact hError

end NLARootSeedAllocatedSharpError
end
