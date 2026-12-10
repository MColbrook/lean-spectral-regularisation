module

public import SpectralRegularisation.Implementation.RootSeedCoefficientDataWork
public import SpectralRegularisation.Implementation.RootSeedBasisBoundsWork

@[expose] public section

/-! Original-input norm to actual allocated clipping data. State transfers
are proved with abstract states before applying concrete SSA captures, so
the norm instances never normalize nested finite instruction sequences. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedAllocatedClippingData
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootSeedKrylovWordBridge NLARootSeedKrylov NLARootSeedClipping
  NLARootSeedHessenbergPair NLARootSeedInitializedMachine
  NLARootSeedCoefficientMatrixMachine NLARootSeedRowUpdateMachine
open scoped Matrix.Norms.L2Operator

theorem resize_clipping_data (m n base : ℕ) (hmn : m=n) (memory : ℕ → ℝ)
    (H : CMatrix m) (eta : ℝ) (hH : upperHessenberg H) (hNorm : ‖H‖ ≤ 100/99)
    (hStored : matrixWords m base memory=clippedH H eta) :
    ∃ pre : CMatrix n,upperHessenberg pre ∧ ‖pre‖ ≤ 100/99 ∧
      matrixWords n base memory=clippedH pre eta := by
  subst n
  exact ⟨H,hH,hNorm,hStored⟩

theorem basis_clipping_data {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedBasisMachine.Output q R s f pairs) (hA : ‖inputMatrix s‖ ≤ 1) :
    ∃ pre : CMatrix (f.indices 0),upperHessenberg pre ∧ ‖pre‖ ≤ 100/99 ∧
      matrixWords (f.indices 0) (f.indices 16) f.memory=clippedH pre (s.registers 89/128) := by
  apply resize_clipping_data (s.indices 0) (f.indices 0) (f.indices 16) h.count.symm f.memory
    (traceLeft pairs*inputMatrix s*traceRight pairs) (s.registers 89/128)
    h.before_clipping_hessenberg (h.before_clipping_norm hA)
  rw [h.hbase,h.hmatrix]
  rfl

theorem basis_clipping_data_transfer {q R : ℕ} {s t f : MachineState}
    {pairs : List (CMatrix (t.indices 0) × CMatrix (t.indices 0))}
    (h : NLARootSeedBasisMachine.Output q R t f pairs)
    (h0 : t.indices 0=s.indices 0) (h15 : t.indices 15=s.indices 15)
    (hm : t.memory=s.memory) (hd : t.registers 89=s.registers 89)
    (hA : ‖inputMatrix s‖ ≤ 1) :
    ∃ pre : CMatrix (f.indices 0),upperHessenberg pre ∧ ‖pre‖ ≤ 100/99 ∧
      matrixWords (f.indices 0) (f.indices 16) f.memory=clippedH pre (s.registers 89/128) := by
  have ht : ‖inputMatrix t‖ ≤ 1 := by
    unfold inputMatrix
    rw [h0,h15,hm]
    exact hA
  obtain ⟨pre,hH,hNorm,hStored⟩ := basis_clipping_data h ht
  rw [hd] at hStored
  exact ⟨pre,hH,hNorm,hStored⟩

theorem characteristic_clipping_data {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedCharacteristicMachine.Output q R s f pairs) (hA : ‖inputMatrix s‖ ≤ 1) :
    ∃ pre : CMatrix (f.indices 0),upperHessenberg pre ∧ ‖pre‖ ≤ 100/99 ∧
      matrixWords (f.indices 0) (f.indices 16) f.memory=clippedH pre (s.registers 89/128) := by
  apply basis_clipping_data_transfer (s:=s) h.seed
  · exact NLARootSeedCharacteristicMachine.capture_low s 0 (by decide)
  · exact NLARootSeedCharacteristicMachine.capture_low s 15 (by decide)
  · exact run_memory _ s
  · exact congrFun (run_reals NLARootSeedCharacteristicMachine.captureAssignments s) 89
  · exact hA

theorem characteristic_clipping_data_transfer {q R : ℕ} {s t f : MachineState}
    {pairs : List (CMatrix (t.indices 0) × CMatrix (t.indices 0))}
    (h : NLARootSeedCharacteristicMachine.Output q R t f pairs)
    (h0 : t.indices 0=s.indices 0) (h15 : t.indices 15=s.indices 15)
    (hm : t.memory=s.memory) (hd : t.registers 89=s.registers 89)
    (hA : ‖inputMatrix s‖ ≤ 1) :
    ∃ pre : CMatrix (f.indices 0),upperHessenberg pre ∧ ‖pre‖ ≤ 100/99 ∧
      matrixWords (f.indices 0) (f.indices 16) f.memory=clippedH pre (s.registers 89/128) := by
  have ht : ‖inputMatrix t‖ ≤ 1 := by
    unfold inputMatrix
    rw [h0,h15,hm]
    exact hA
  obtain ⟨pre,hH,hNorm,hStored⟩ := characteristic_clipping_data h ht
  rw [hd] at hStored
  exact ⟨pre,hH,hNorm,hStored⟩

theorem first_allocated_clipping_data {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedAllocatedMachine.Output q R s f pairs) (hA : ‖inputMatrix s‖ ≤ 1) :
    ∃ pre : CMatrix (f.indices 0),upperHessenberg pre ∧ ‖pre‖ ≤ 100/99 ∧
      matrixWords (f.indices 0) (f.indices 16) f.memory=clippedH pre (s.registers 89/128) := by
  apply characteristic_clipping_data_transfer (s:=s) h.characteristic
  · exact (NLARootSeedAllocatedMachine.allocator_values s).1
  · exact (NLARootSeedAllocatedMachine.allocator_values s).2.1
  · exact run_memory _ s
  · exact congrFun (run_reals NLARootSeedAllocatedMachine.allocatorAssignments s) 89
  · exact hA

theorem allocated_clipping_data {q R : ℕ} {s f : MachineState}
    (h : NLARootSeedCoefficientAllocatedMachine.Output q R s f)
    (hn : 2 ≤ s.indices 0) (hA : ‖inputMatrix s‖ ≤ 1) :
    ∃ pre : CMatrix (f.indices 0),upperHessenberg pre ∧ ‖pre‖ ≤ 100/99 ∧
      matrixWords (f.indices 0) (f.indices 16) f.memory=clippedH pre (s.registers 89/128) := by
  rcases h.stage_witness with ⟨mid,pairs,hMid,hC⟩
  obtain ⟨pre,hH,hNorm,hStored⟩ := first_allocated_clipping_data hMid hA
  have hBefore := characteristic_hbase_before_reverse hMid.characteristic
    (NLARootSeedAllocatedMachine.allocator_layout s hn)
  apply resize_clipping_data (mid.indices 0) (f.indices 0) (f.indices 16) hC.count.symm f.memory
    pre (s.registers 89/128) hH hNorm
  rw [hC.hbase,hC.matrix_preserved (mid.indices 0) (mid.indices 16) hBefore]
  exact hStored

theorem allocated_matrix_norm {q R : ℕ} {s f : MachineState}
    (h : NLARootSeedCoefficientAllocatedMachine.Output q R s f)
    (hn : 2 ≤ s.indices 0) (hA : ‖inputMatrix s‖ ≤ 1)
    (hd : 0 ≤ s.registers 89) (hu : s.registers 89 ≤ 1) :
    ‖matrixWords (f.indices 0) (f.indices 16) f.memory‖ ≤ 2 := by
  obtain ⟨pre,hH,hNorm,hStored⟩ := allocated_clipping_data h hn hA
  rw [hStored]
  exact le_of_lt (clippedH_norm_lt_two pre (s.registers 89/128) (by positivity) (by linarith) hNorm)

end NLARootSeedAllocatedClippingData
end
