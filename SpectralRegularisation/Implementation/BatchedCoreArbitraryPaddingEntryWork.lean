module

public import SpectralRegularisation.Implementation.BatchedCoreArbitraryOrderSelectionWork
public import SpectralRegularisation.Implementation.BatchedCoreInputStateWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreArbitraryPaddingEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLABatchedCoreTwoProductData NLABatchedCoreArbitraryOrderData NLABatchedCoreArbitraryOrderSetup
open NLABatchedCoreHalfSwapCoefficient NLAPolynomialCoefficientArrayView

def leftEntry : Program := sequenceProgram (program leftAssignments)
  NLABatchedPolynomialWindowProgram.panelProgram
def rightEntry : Program := sequenceProgram (program rightAssignments)
  NLABatchedPolynomialWindowProgram.panelProgram

theorem leftEntry_correct (L : Layout) (N depth : ℕ) (s : MachineState)
    (hp : s.pc=0) (hc : PaddedCached L N depth s) (hn : L.halfPrecision ≤ N)
    (hV : L.left+2*(L.alpha*L.halfPrecision) ≤ L.buffer) :
    ∃ ticks t,execute leftEntry ticks s=some t ∧ Halted leftEntry t ∧
      ticks ≤ L.alpha*(8*N+12*L.halfPrecision+41)+57 ∧ PaddedCached L N depth t ∧
      Rows t.memory (NLABatchedCoreArbitraryOrderData.leftBase L) L.alpha N
        (fun row=>Polynomial.X^(gap L N)*rowPolynomial s.memory L.left L.halfPrecision row) ∧
      (∀ z,z<NLABatchedCoreArbitraryOrderData.leftBase L ∨ NLABatchedCoreArbitraryOrderData.leftBase L+2*N*L.alpha ≤ z → t.memory z=s.memory z) ∧
      (∀ i,28000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run leftAssignments s
  obtain ⟨ea,ha,_pa⟩:=program_correct leftAssignments s hp
  have hLen : leftAssignments.length=14 := by decide
  have ia:=left_values L N depth s hc
  obtain ⟨tt,b,eb,hb,ct,rows,mb,ib,rb⟩:=
    NLABatchedCoreRowPadding.rowPaddingProgram_correct L.alpha L.halfPrecision N
      (gap L N) L.left (NLABatchedCoreArbitraryOrderData.leftBase L) {a with pc:=0} rfl
        (NLABatchedCoreInputState.window_inputs_pc _ a ia 0)
        (source_before_left L hV) (le_of_eq (padding_shift L N hn))
  have hca : PaddedCached L N depth {a with pc:=0} := by
    apply padded_transfer L N depth s {a with pc:=0} hc
    intro i his
    change (run leftAssignments s).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have h : ∀ a∈leftAssignments,destination a<27400 := by simp [leftAssignments,destination]
    have hd:=h a ha
    omega
  have hcb : PaddedCached L N depth b := padded_transfer L N depth {a with pc:=0} b hca
    (fun i his=>ib i (by omega))
  let t:=relocateState (program leftAssignments).length b
  have he:=execute_sequence (program leftAssignments) NLABatchedPolynomialWindowProgram.panelProgram
    s a b 14 tt (by simpa only [hLen] using ea) ha eb
  have ht : Halted leftEntry t := halted_sequence _ _ b hb
  have hct : PaddedCached L N depth t := padded_transfer L N depth b t hcb (fun _ _=>rfl)
  refine ⟨14+1+tt,t,he,ht,by omega,hct,?_,?_,?_,?_⟩
  · simpa only [t,relocateState,a,run_memory] using rows
  · intro z hz
    exact (mb z hz).trans (congrFun (run_memory leftAssignments s) z)
  · intro i his
    apply Eq.trans (ib i (by omega))
    change (run leftAssignments s).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have h : ∀ a∈leftAssignments,destination a<28000 := by simp [leftAssignments,destination]
    have hd:=h a ha
    omega
  · intro i his
    exact (rb i his).trans (congrFun (run_reals leftAssignments s) i)

theorem rightEntry_correct (L : Layout) (N depth : ℕ) (s : MachineState)
    (hp : s.pc=0) (hc : PaddedCached L N depth s) (hn : L.halfPrecision ≤ N)
    (hW : L.right+2*(L.beta*L.halfPrecision) ≤ L.buffer) :
    ∃ ticks t,execute rightEntry ticks s=some t ∧ Halted rightEntry t ∧
      ticks ≤ L.beta*(8*N+12*L.halfPrecision+41)+57 ∧ PaddedCached L N depth t ∧
      Rows t.memory (NLABatchedCoreArbitraryOrderData.rightBase L N) L.beta N
        (fun row=>rowPolynomial s.memory L.right L.halfPrecision row) ∧
      (∀ z,z<NLABatchedCoreArbitraryOrderData.rightBase L N ∨ NLABatchedCoreArbitraryOrderData.rightBase L N+2*N*L.beta ≤ z → t.memory z=s.memory z) ∧
      (∀ i,28000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run rightAssignments s
  obtain ⟨ea,ha,_pa⟩:=program_correct rightAssignments s hp
  have hLen : rightAssignments.length=14 := by decide
  have ia:=right_values L N depth s hc
  obtain ⟨tt,b,eb,hb,ct,rows,mb,ib,rb⟩:=
    NLABatchedCoreRowPadding.rowPaddingProgram_correct L.beta L.halfPrecision N
      0 L.right (NLABatchedCoreArbitraryOrderData.rightBase L N) {a with pc:=0} rfl
        (NLABatchedCoreInputState.window_inputs_pc _ a ia 0)
        (source_before_right L N hW) (by simpa only [Nat.zero_add] using hn)
  have hca : PaddedCached L N depth {a with pc:=0} := by
    apply padded_transfer L N depth s {a with pc:=0} hc
    intro i his
    change (run rightAssignments s).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have h : ∀ a∈rightAssignments,destination a<27400 := by simp [rightAssignments,destination]
    have hd:=h a ha
    omega
  have hcb : PaddedCached L N depth b := padded_transfer L N depth {a with pc:=0} b hca
    (fun i his=>ib i (by omega))
  let t:=relocateState (program rightAssignments).length b
  have he:=execute_sequence (program rightAssignments) NLABatchedPolynomialWindowProgram.panelProgram
    s a b 14 tt (by simpa only [hLen] using ea) ha eb
  have ht : Halted rightEntry t := halted_sequence _ _ b hb
  have hct : PaddedCached L N depth t := padded_transfer L N depth b t hcb (fun _ _=>rfl)
  refine ⟨14+1+tt,t,he,ht,by omega,hct,?_,?_,?_,?_⟩
  · simpa only [t,relocateState,a,run_memory,pow_zero,one_mul] using rows
  · intro z hz
    exact (mb z hz).trans (congrFun (run_memory rightAssignments s) z)
  · intro i his
    apply Eq.trans (ib i (by omega))
    change (run rightAssignments s).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have h : ∀ a∈rightAssignments,destination a<28000 := by simp [rightAssignments,destination]
    have hd:=h a ha
    omega
  · intro i his
    exact (rb i his).trans (congrFun (run_reals rightAssignments s) i)

end NLABatchedCoreArbitraryPaddingEntry
