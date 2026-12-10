module

/- Attributed source port of BatchedOrdinaryRowPaddingWork; original pinned source SHA256 8ed26fcfbaaeaefac45d0df22e16aa348fbbc739a4d278d4ec91402986de1c7b. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRowPaddingWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! A fixed ordinary-input ABI for the already checked physical zero-fill
window. All count/stride/shift metadata is computed from raw dimensions.
The window/copy arithmetic is reused with zero repeated proof credit. -/
noncomputable section
namespace NLAFFTClientBatchedOrdinaryRowPadding
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedCoreRowPadding NLABatchedPolynomialWindowData

def assignments : List Assignment := [
  .literal 28589 0,.add 28580 0 28589,.add 28581 1 28589,
  .add 28582 2 28589,.add 28583 3 28589,
  .add 0 28580 28589,.add 1 28580 28589,.literal 2 1,
  .add 3 28581 28589,.add 4 28582 28589,.literal 5 0,.literal 6 0,
  .add 7 28581 28589,.literal 8 0,.mul 9 28580 28581,.literal 10 1,.add 11 28583 28589]

def rowPaddingProgram : Program:=sequenceProgram (program assignments) NLABatchedPolynomialWindowProgram.panelProgram

theorem assignments_length : assignments.length=17 := by decide

theorem inputs (rows count precision shift source output : ℕ) (s : MachineState)
    (h0 : s.indices 0=rows) (h1 : s.indices 1=count) (h2 : s.indices 2=precision)
    (h3 : s.indices 3=shift) (h15 : s.indices 15=source) (h16 : s.indices 16=output) :
    Inputs (panel rows count precision shift source output) (run assignments s) := by
  constructor <;> simp [panel,assignments,run,applyAssignment,destination,value,h0,h1,h2,h3,h15,h16]

theorem setup_high (s : MachineState) (i : ℕ) (hi : 28590 ≤ i) : (run assignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hd : ∀ a∈assignments,destination a<28590 := by simp [assignments,destination]
  have h:=hd a ha
  omega

theorem rowPaddingProgram_correct (rows count precision shift source output : ℕ) (s : MachineState)
    (hpc : s.pc=0) (h0 : s.indices 0=rows) (h1 : s.indices 1=count) (h2 : s.indices 2=precision)
    (h3 : s.indices 3=shift) (h15 : s.indices 15=source) (h16 : s.indices 16=output)
    (hBefore : source+2*(rows*count+count) ≤ output) (hShift : shift+count ≤ precision) :
    ∃ ticks t,execute rowPaddingProgram ticks s=some t ∧ Halted rowPaddingProgram t ∧
      ticks ≤ rows*(8*precision+12*count+41)+60 ∧
      t.indices 0=rows ∧ t.indices 2=precision ∧ t.indices 15=output ∧
      t.indices 16=output+2*precision*rows ∧
      NLAFFTClientBatchedCoreHalfSwapCoefficient.Rows t.memory output rows precision
        (fun row=>Polynomial.X^shift*NLAFFTClientPolynomialCoefficientArrayView.rowPolynomial s.memory source count row) ∧
      (∀ z,z<output ∨ output+2*precision*rows ≤ z → t.memory z=s.memory z) ∧
      (∀ i,28590 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run assignments s
  obtain ⟨ea,ha,_pa⟩:=program_correct assignments s hpc
  have hi:=inputs rows count precision shift source output s h0 h1 h2 h3 h15 h16
  have hi0 : Inputs (panel rows count precision shift source output) {a with pc:=0}:=
    ⟨hi.outRows,hi.sourceRows,hi.sourceCols,hi.sourceCount,hi.outCount,hi.rowStart,hi.colStart,
      hi.rowStride,hi.colStride,hi.rowCap,hi.outCols,hi.shift,hi.source,hi.output⟩
  obtain ⟨tt,b,eb,hb,_pb,ct,completed,b0,_b1,b2,b15,b16,mb,ib,rb⟩:=
    NLABatchedPolynomialWindowExecution.panelProgram_correct (panel rows count precision shift source output)
      {a with pc:=0} rfl hi0 (by simpa only [panel,Nat.mul_one,Nat.mul_zero,Nat.add_zero] using hBefore) hShift
  have hv:=completed_rows rows count precision shift source output a.memory b.memory
    (by simpa only [panel,Nat.mul_one] using completed)
  let t:=relocateState (program assignments).length b
  have he:=execute_sequence (program assignments) NLABatchedPolynomialWindowProgram.panelProgram
    s a b 17 tt (by simpa only [assignments_length] using ea) ha eb
  have ht : Halted rowPaddingProgram t:=halted_sequence _ _ b hb
  have hct : tt ≤ rows*(8*precision+12*count+41)+42:=by simpa only [panel,Nat.mul_one] using ct
  refine ⟨17+1+tt,t,he,ht,by omega,b0,b2,b15,?_,?_,?_,?_,?_⟩
  · simpa only [t,relocateState,outputCursor,panel,Nat.mul_one,Nat.mul_comm rows (2*precision)] using b16
  · simpa only [t,relocateState,a,run_memory] using hv
  · intro z hz
    exact (mb z (by simpa only [panel,Nat.mul_one] using hz)).trans (congrFun (run_memory assignments s) z)
  · intro i hi
    exact (ib i (by omega)).trans (setup_high s i hi)
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals assignments s) i)

end NLAFFTClientBatchedOrdinaryRowPadding
