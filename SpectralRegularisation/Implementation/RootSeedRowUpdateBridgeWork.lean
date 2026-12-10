module

public import SpectralRegularisation.Implementation.RootSeedRowUpdateProgramWork
public import SpectralRegularisation.Implementation.RootSeedCoefficientAllocatedExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLARootSeedCoefficientMatrixMachine

theorem coefficient_frontier_after_reverse (q R : ℕ) (s : MachineState) :
    NLARootSeedCoefficientMatrixMachine.reverseBase q R s ≤
      NLARootSeedCoefficientMatrixMachine.workspaceEnd q R s := by
  unfold NLARootSeedCoefficientMatrixMachine.workspaceEnd
    NLARootSeedCoefficientMatrixMachine.inverseBase NLARootSeedCoefficientMatrixMachine.productBase
    NLARootSeedCoefficientMatrixMachine.upperBase NLARootSeedCoefficientMatrixMachine.polynomialFrontier
  omega

theorem characteristic_hbase_before_reverse {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedCharacteristicMachine.Output q R s f pairs)
    (hL : NLARootSeedBasisMachine.Layout s) :
    f.indices 16+2*(f.indices 0*f.indices 0) ≤
      NLARootSeedCoefficientMatrixMachine.reverseBase q R f := by
  obtain ⟨h0,h19,h20,h24⟩ := characteristic_pointer_values h
  have h16 : f.indices 16=s.indices 16 :=
    h.seed.hbase.trans (NLARootSeedCharacteristicMachine.capture_low s 16 (by decide))
  have hh := hL.matrix_before_c (s.indices 16) (by simp)
  rw [h16,h0]
  unfold NLARootSeedCoefficientMatrixMachine.reverseBase
    NLARootSeedCoefficientMatrixMachine.polynomialFrontier
  rw [h0,h20,h24]
  nlinarith

theorem coefficientAllocated_layout {q R : ℕ} {s f : MachineState}
    (h : NLARootSeedCoefficientAllocatedMachine.Output q R s f)
    (hq : 2 ≤ q) (hn : 2 ≤ s.indices 0) : Layout f := by
  rcases h.stage_witness with ⟨mid,pairs,hMid,hC⟩
  have hCount := allocated_count hMid
  have hInputs := allocated_coefficient_inputs hMid hq hn
  have hH := characteristic_hbase_before_reverse hMid.characteristic
    (NLARootSeedAllocatedMachine.allocator_layout s hn)
  have hCap := coefficient_frontier_after_reverse q R mid
  constructor
  · exact h.count ▸ hn
  · rw [hC.hbase,hC.count,hC.frontier]
    exact hH.trans hCap
  · rw [hC.pbase,hC.count,hC.frontier]
    exact hInputs.1.polynomial_end.trans hCap
  · rw [hC.inverse,hC.count,hC.frontier]
    exact inverse_output_before_frontier q R {mid with pc:=0}

theorem Layout.pointer_transfer {s f : MachineState} (h : Layout s)
    (h0 : f.indices 0=s.indices 0) (h16 : f.indices 16=s.indices 16)
    (h26 : f.indices 26=s.indices 26) (h30 : f.indices 30=s.indices 30)
    (h31 : f.indices 31=s.indices 31) : Layout f := by
  constructor
  · simpa only [h0] using h.dimension
  · simpa only [h0,h16,h31] using h.h_end
  · simpa only [h0,h26,h31] using h.polynomial_end
  · simpa only [h0,h30,h31] using h.inverse_end

end NLARootSeedRowUpdateMachine
end
