module

public import SpectralRegularisation.Implementation.RootSeedPrefixReductionDataWork

@[expose] public section

/-! Retained reduction matrices and their actual allocation spans after
the checked coefficient-matrix stage. All four earlier arrays lie below
the first new coefficient buffer and hence below the returned frontier. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixReductionAllocation
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootSeedKrylovWordBridge NLARootSeedCoefficientMatrixMachine NLARootSeedPrefixReductionData

theorem characteristic_pointers {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedCharacteristicMachine.Output q R s f pairs) :
    f.indices 16=s.indices 16 ∧ f.indices 17=s.indices 17 ∧
      f.indices 18=s.indices 18 ∧ f.indices 23=s.indices 23 := by
  refine ⟨?_,?_,?_,?_⟩
  · exact h.seed.hbase.trans (NLARootSeedCharacteristicMachine.capture_low s 16 (by decide))
  · exact h.seed.ubase.trans (NLARootSeedCharacteristicMachine.capture_low s 17 (by decide))
  · exact h.seed.vbase.trans (NLARootSeedCharacteristicMachine.capture_low s 18 (by decide))
  · exact h.seed.bbase.trans (NLARootSeedCharacteristicMachine.capture_low s 23 (by decide))

theorem allocated_pointer_order {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedAllocatedMachine.Output q R s f pairs) :
    f.indices 16 ≤ f.indices 23 ∧ f.indices 17 ≤ f.indices 23 ∧ f.indices 18 ≤ f.indices 23 := by
  rcases characteristic_pointers h.characteristic with ⟨h16,h17,h18,h23⟩
  rcases NLARootSeedAllocatedMachine.allocator_values s with ⟨_,_,a16,a17,a18,_,_,_,_,a23,_⟩
  constructor
  · rw [h16,h23]
    change (run NLARootSeedAllocatedMachine.allocatorAssignments s).indices 16 ≤
      (run NLARootSeedAllocatedMachine.allocatorAssignments s).indices 23
    rw [a16,a23]
    omega
  · constructor
    · rw [h17,h23]
      change (run NLARootSeedAllocatedMachine.allocatorAssignments s).indices 17 ≤
        (run NLARootSeedAllocatedMachine.allocatorAssignments s).indices 23
      rw [a17,a23]
      omega
    · rw [h18,h23]
      change (run NLARootSeedAllocatedMachine.allocatorAssignments s).indices 18 ≤
        (run NLARootSeedAllocatedMachine.allocatorAssignments s).indices 23
      rw [a18,a23]
      omega

theorem reverse_le_frontier {q R : ℕ} {initial final : MachineState} (h : Output q R initial final) :
    reverseBase q R initial ≤ final.indices 31 := by
  rw [h.frontier]
  unfold workspaceEnd inverseBase productBase upperBase
  unfold polynomialFrontier
  omega

theorem coefficient_reduction_spans {q R : ℕ} {s f : MachineState}
    (h : NLARootSeedCoefficientAllocatedMachine.Output q R s f) (hn : 2 ≤ s.indices 0) :
    f.indices 16+2*(s.indices 0*s.indices 0) ≤ f.indices 31 ∧
      f.indices 17+2*(s.indices 0*s.indices 0) ≤ f.indices 31 ∧
      f.indices 18+2*(s.indices 0*s.indices 0) ≤ f.indices 31 ∧
      f.indices 23+2*(s.indices 0*s.indices 0) ≤ f.indices 31 := by
  rcases h.stage_witness with ⟨mid,pairs,hMid,hC⟩
  have ho := allocated_pointer_order hMid
  have hb := allocated_bbase_before_reverse hMid hn
  have hf := reverse_le_frontier hC
  rw [hC.hbase,hC.ubase,hC.vbase,hC.bbase]
  constructor
  · exact (Nat.add_le_add_right ho.1 _).trans (hb.trans hf)
  · constructor
    · exact (Nat.add_le_add_right ho.2.1 _).trans (hb.trans hf)
    · exact ⟨(Nat.add_le_add_right ho.2.2 _).trans (hb.trans hf),hb.trans hf⟩

theorem coefficient_reduction_data {q R : ℕ} {s f : MachineState}
    (h : NLARootSeedCoefficientAllocatedMachine.Output q R s f)
    (hn : 2 ≤ s.indices 0) (hd : 0 < s.registers 89) :
    Data (s.indices 0) (s.indices 15) (f.indices 16) (f.indices 17) (f.indices 18) (f.indices 23)
      s.memory f.memory (s.registers 89) := by
  rcases h.stage_witness with ⟨mid,pairs,hMid,hC⟩
  have hData := allocated_data hMid hd
  have ho := allocated_pointer_order hMid
  have hb := allocated_bbase_before_reverse hMid hn
  rw [hC.hbase,hC.ubase,hC.vbase,hC.bbase]
  exact data_memory_transfer hData
    (hC.matrix_preserved _ _ ((Nat.add_le_add_right ho.1 _).trans hb))
    (hC.matrix_preserved _ _ ((Nat.add_le_add_right ho.2.1 _).trans hb))
    (hC.matrix_preserved _ _ ((Nat.add_le_add_right ho.2.2 _).trans hb))
    (hC.matrix_preserved _ _ hb)

end NLARootSeedPrefixReductionAllocation
end
