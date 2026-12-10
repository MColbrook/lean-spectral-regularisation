module

public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixBridgeWork
public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientMatrixMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem Output.fields_transfer {q R : ℕ} {initial s f : MachineState}
    (h : Output q R initial s) (hm : f.memory=s.memory)
    (hr : f.registers=s.registers) (hi : f.indices=s.indices) : Output q R initial f := by
  refine ⟨h.toReturned.indices_transfer hi,?_⟩
  exact h.data.transfer
    (h.data.allocated.preserved (fun i _ _ => congrFun hi i)) hm
    ⟨fun i _ => congrFun hi i,fun r _ => congrFun hr r⟩

theorem Output.matrix_preserved {q R : ℕ} {initial f : MachineState}
    (h : Output q R initial f) (n base : ℕ)
    (hbase : base+2*(n*n) ≤ reverseBase q R initial) :
    NLARootSeedKrylovWordBridge.matrixWords n base f.memory=
      NLARootSeedKrylovWordBridge.matrixWords n base initial.memory :=
  NLARootSeedInverseMachine.matrix_below n base (reverseBase q R initial) initial f hbase
    (fun addr ha => h.data.outside addr (Or.inl ha))

theorem characteristic_bbase_before_reverse {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedCharacteristicMachine.Output q R s f pairs)
    (hL : NLARootSeedBasisMachine.Layout s) :
    f.indices 23+2*(f.indices 0*f.indices 0) ≤ reverseBase q R f := by
  obtain ⟨h0,h19,h20,h24⟩ := characteristic_pointer_values h
  have h23 : f.indices 23=s.indices 23 :=
    h.seed.bbase.trans (NLARootSeedCharacteristicMachine.capture_low s 23 (by decide))
  rw [h23,h0]
  unfold reverseBase polynomialFrontier
  rw [h0,h20,h24]
  have hb := hL.bc
  nlinarith

theorem allocated_count {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedAllocatedMachine.Output q R s f pairs) :
    f.indices 0=s.indices 0 :=
  (characteristic_pointer_values h.characteristic).1.trans
    (NLARootSeedAllocatedMachine.allocator_values s).1

theorem allocated_bbase_before_reverse {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedAllocatedMachine.Output q R s f pairs) (hn : 2 ≤ s.indices 0) :
    f.indices 23+2*(s.indices 0*s.indices 0) ≤ reverseBase q R f := by
  have hh := characteristic_bbase_before_reverse h.characteristic
    (NLARootSeedAllocatedMachine.allocator_layout s hn)
  rw [allocated_count h] at hh
  exact hh

end NLARootSeedCoefficientMatrixMachine
end
