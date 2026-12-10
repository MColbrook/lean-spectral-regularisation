module

public import SpectralRegularisation.Implementation.RootSeedAllocatedSharpErrorWork

@[expose] public section

/-! A transportable certificate for the physically stored original
reduction. Its dimension is abstract before SSA captures are instantiated. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixReductionData
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootSeedKrylovWordBridge NLARootSeedInitializedMachine NLARootSeedHessenbergPair
open scoped Matrix.Norms.L2Operator

structure Data (n original H L R B : ℕ) (inputMemory memory : ℕ → ℝ) (delta : ℝ) : Prop where
  left_right : matrixWords n L memory*matrixWords n R memory=1
  right_left : matrixWords n R memory*matrixWords n L memory=1
  left_norm : ‖matrixWords n L memory‖ ≤ 1
  right_norm : ‖matrixWords n R memory‖ ≤ 100/99
  conjugation : matrixWords n B memory=matrixWords n R memory*matrixWords n H memory*matrixWords n L memory
  error : ‖matrixWords n B memory-matrixWords n original inputMemory‖ < delta/32

theorem data_resize (m n original H L R B : ℕ) (hmn : m=n) (inputMemory memory : ℕ → ℝ) (delta : ℝ)
    (h : Data m original H L R B inputMemory memory delta) : Data n original H L R B inputMemory memory delta := by
  subst n
  exact h

theorem data_memory_transfer {n original H L R B : ℕ} {inputMemory before after : ℕ → ℝ} {delta : ℝ}
    (h : Data n original H L R B inputMemory before delta)
    (hH : matrixWords n H after=matrixWords n H before) (hL : matrixWords n L after=matrixWords n L before)
    (hR : matrixWords n R after=matrixWords n R before) (hB : matrixWords n B after=matrixWords n B before) :
    Data n original H L R B inputMemory after delta := by
  constructor
  · simpa only [hL,hR] using h.left_right
  · simpa only [hL,hR] using h.right_left
  · simpa only [hL] using h.left_norm
  · simpa only [hR] using h.right_norm
  · simpa only [hH,hL,hR,hB] using h.conjugation
  · simpa only [hB] using h.error

theorem basis_data {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedBasisMachine.Output q R s f pairs) (hd : 0 < s.registers 89) :
    Data (s.indices 0) (s.indices 15) (f.indices 16) (f.indices 17) (f.indices 18) (f.indices 23)
      s.memory f.memory (s.registers 89) := by
  have hL : matrixWords (s.indices 0) (f.indices 17) f.memory=traceLeft pairs := by rw [h.ubase];exact h.umatrix
  have hR : matrixWords (s.indices 0) (f.indices 18) f.memory=traceRight pairs := by rw [h.vbase];exact h.vmatrix
  have hH : matrixWords (s.indices 0) (f.indices 16) f.memory=reducedH s pairs := by rw [h.hbase];exact h.hmatrix
  constructor
  · rw [hL,hR];exact h.transform_left_inverse
  · rw [hL,hR];exact h.transform_right_inverse
  · rw [hL];exact h.left_norm
  · rw [hR];exact h.right_norm
  · rw [hL,hR,hH,h.bbase];exact h.perturbation
  · exact NLARootSeedAllocatedSharpError.basis_error_32 h hd

theorem basis_data_transfer {q R : ℕ} {s t f : MachineState}
    {pairs : List (CMatrix (t.indices 0) × CMatrix (t.indices 0))}
    (h : NLARootSeedBasisMachine.Output q R t f pairs)
    (h0 : t.indices 0=s.indices 0) (h15 : t.indices 15=s.indices 15)
    (hm : t.memory=s.memory) (hd : t.registers 89=s.registers 89) (hDelta : 0 < s.registers 89) :
    Data (s.indices 0) (s.indices 15) (f.indices 16) (f.indices 17) (f.indices 18) (f.indices 23)
      s.memory f.memory (s.registers 89) := by
  apply data_resize (t.indices 0) (s.indices 0) _ _ _ _ _ h0
  simpa only [h15,hm,hd] using basis_data h (by rw [hd];exact hDelta)

theorem characteristic_data {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedCharacteristicMachine.Output q R s f pairs) (hDelta : 0 < s.registers 89) :
    Data (s.indices 0) (s.indices 15) (f.indices 16) (f.indices 17) (f.indices 18) (f.indices 23)
      s.memory f.memory (s.registers 89) := by
  apply basis_data_transfer (s:=s) h.seed
  · exact NLARootSeedCharacteristicMachine.capture_low s 0 (by decide)
  · exact NLARootSeedCharacteristicMachine.capture_low s 15 (by decide)
  · exact run_memory _ s
  · exact congrFun (run_reals NLARootSeedCharacteristicMachine.captureAssignments s) 89
  · exact hDelta

theorem characteristic_data_transfer {q R : ℕ} {s t f : MachineState}
    {pairs : List (CMatrix (t.indices 0) × CMatrix (t.indices 0))}
    (h : NLARootSeedCharacteristicMachine.Output q R t f pairs)
    (h0 : t.indices 0=s.indices 0) (h15 : t.indices 15=s.indices 15)
    (hm : t.memory=s.memory) (hd : t.registers 89=s.registers 89) (hDelta : 0 < s.registers 89) :
    Data (s.indices 0) (s.indices 15) (f.indices 16) (f.indices 17) (f.indices 18) (f.indices 23)
      s.memory f.memory (s.registers 89) := by
  apply data_resize (t.indices 0) (s.indices 0) _ _ _ _ _ h0
  simpa only [h15,hm,hd] using characteristic_data h (by rw [hd];exact hDelta)

theorem allocated_data {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedAllocatedMachine.Output q R s f pairs) (hDelta : 0 < s.registers 89) :
    Data (s.indices 0) (s.indices 15) (f.indices 16) (f.indices 17) (f.indices 18) (f.indices 23)
      s.memory f.memory (s.registers 89) := by
  apply characteristic_data_transfer (s:=s) h.characteristic
  · exact (NLARootSeedAllocatedMachine.allocator_values s).1
  · exact (NLARootSeedAllocatedMachine.allocator_values s).2.1
  · exact run_memory _ s
  · exact congrFun (run_reals NLARootSeedAllocatedMachine.allocatorAssignments s) 89
  · exact hDelta

end NLARootSeedPrefixReductionData
end
