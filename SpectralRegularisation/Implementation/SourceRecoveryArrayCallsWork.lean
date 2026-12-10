module

public import SpectralRegularisation.Implementation.SourceRecoveryProductCallsWork
public import SpectralRegularisation.Implementation.MemoryZeroWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceRecoveryArrayCalls
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceGramCallTools NLASourceRecoveryProductCalls NLARectangularCropRoot
open scoped ComplexConjugate

theorem zero_words_matrix (memory : ℕ → ℝ) (base rows cols : ℕ)
    (h : ∀ j<2*rows*cols, memory (base+j)=0) : readRect memory base rows cols=0 := by
  funext i j
  have hr := Nat.mul_le_mul_left cols (Nat.succ_le_of_lt i.isLt)
  have hc := j.isLt
  apply Complex.ext <;> dsimp [readRect]
  · exact h _ (by nlinarith)
  · simpa only [Nat.add_assoc] using h (2*(cols*i.val+j.val)+1) (by nlinarith)

theorem zero_call (cutoff : ℕ) (hCutoff : 4 ≤ cutoff)
    (args : List Assignment) (hLow : LowArguments cutoff args)
    (count output : ℕ) (s : MachineState)
    (hCount : (run args {s with pc:=0}).indices 0=count)
    (hOutput : (run args {s with pc:=0}).indices 16=output) :
    ∃ ticks final, ChainExecution [program args,NLAMemoryZero.zeroProgram] s ticks final ∧
      ticks ≤ 4*count+5+args.length+2 ∧
      (∀ j<count, final.memory (output+j)=0) ∧
      (∀ x<output, final.memory x=s.memory x) ∧
      (∀ i, cutoff ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨t,final,he,hh,_,ht,hValue,hm,_,_,hi,hr⟩ :=
    NLAMemoryZero.zeroProgram_correct count output {run args {s with pc:=0} with pc:=0} rfl hCount hOutput
  exact ⟨args.length+t+2,final,pair_trace args _ s final t he hh,by omega,hValue,
    pair_prefix args s final output (by intro x hx;exact hm x (Or.inl hx)),
    pair_frame cutoff args hLow s final (by intro i hi';exact hi i (by omega)),
    pair_real_frame args s final (by intro i hi';exact hr i (by omega))⟩

theorem stack_call (cutoff : ℕ) (hCutoff : 7720 ≤ cutoff)
    (args : List Assignment) (hLow : LowArguments cutoff args)
    (rows cols left right output : ℕ) (s : MachineState)
    (hInput : NLASourceRowStackProgram.Inputs rows cols left right output (run args {s with pc:=0}))
    (hLeft : left+2*rows*cols ≤ output) (hRight : right+2*rows*cols ≤ output) :
    ∃ ticks final, ChainExecution [program args,NLASourceRowStackProgram.stackProgram] s ticks final ∧
      ticks ≤ 24*rows*cols+28+args.length+2 ∧
      readRect final.memory output (rows+rows) cols=
        NLASourceStructuredGramAlgebra.stackRows (readRect s.memory left rows cols) (readRect s.memory right rows cols) ∧
      (∀ x<output, final.memory x=s.memory x) ∧
      (∀ i, cutoff ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨t,final,he,hh,_,ht,hValue,_,hm,hi,hr⟩ :=
    NLASourceRowStackRoot.stackProgram_correct rows cols left right output
      {run args {s with pc:=0} with pc:=0} rfl
      ⟨hInput.rows_eq,hInput.cols_eq,hInput.left_eq,hInput.right_eq,hInput.output_eq⟩ hLeft hRight
  refine ⟨args.length+t+2,final,pair_trace args _ s final t he hh,by omega,?_,
    pair_prefix args s final output (by intro x hx;exact hm x (Or.inl hx)),
    pair_frame cutoff args hLow s final (by intro i hi';exact hi i (by omega)),
    pair_real_frame args s final (by intro i hi';exact hr i (by omega))⟩
  simpa only [run_memory] using hValue

theorem transpose_call (cutoff : ℕ) (hCutoff : 1530 ≤ cutoff)
    (args : List Assignment) (hLow : LowArguments cutoff args)
    (rows cols source output : ℕ) (s : MachineState)
    (hInput : NLARectangularConjugateTranspose.Inputs rows cols source output (run args {s with pc:=0})) :
    ∃ ticks final, ChainExecution [program args,NLARectangularConjugateTranspose.transposeProgram] s ticks final ∧
      ticks ≤ 80*(rows+cols+1)^2+args.length+2 ∧
      readRect final.memory output cols rows=(readRect s.memory source rows cols)ᴴ ∧
      (∀ x<output, final.memory x=s.memory x) ∧
      (∀ i, cutoff ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨t,final,he,hh,_,ht,hValue,_,hm,hi,hr⟩ :=
    NLARectangularTransposeRoot.transposeProgram_correct rows cols source output
      {run args {s with pc:=0} with pc:=0} rfl
      ⟨hInput.rows_eq,hInput.cols_eq,hInput.source_eq,hInput.output_eq⟩
  have hFresh : output ≤ NLARectangularConjugateTranspose.freshBase rows cols source output := by
    dsimp [NLARectangularConjugateTranspose.freshBase]
    omega
  refine ⟨args.length+t+2,final,pair_trace args _ s final t he hh,by omega,?_,
    pair_prefix args s final output (by intro x hx;exact hm x (Or.inl hx) (Or.inl (by omega))),
    pair_frame cutoff args hLow s final (by intro i hi';exact hi i (by omega)),
    pair_real_frame args s final (by intro i hi';exact hr i (by omega))⟩
  simpa only [run_memory] using hValue

theorem negative_call (cutoff : ℕ) (hCutoff : 7 ≤ cutoff)
    (args : List Assignment) (hLow : LowArguments cutoff args)
    (rows cols source output : ℕ) (s : MachineState)
    (hCount : (run args {s with pc:=0}).indices 0=2*rows*cols)
    (hSource : (run args {s with pc:=0}).indices 15=source)
    (hOutput : (run args {s with pc:=0}).indices 17=output)
    (hSeparate : output+2*rows*cols ≤ source ∨ source+2*rows*cols ≤ output) :
    ∃ ticks final, ChainExecution [program args,NLASourceWordNegation.negateProgram] s ticks final ∧
      ticks ≤ 7*(2*rows*cols)+7+args.length+2 ∧
      readRect final.memory output rows cols= -readRect s.memory source rows cols ∧
      (∀ x<output, final.memory x=s.memory x) ∧
      (∀ i, cutoff ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨t,final,he,hh,_,ht,hValue,hm,_,hi,hr⟩ :=
    NLASourceWordNegation.negateProgram_correct (2*rows*cols) source output
      {run args {s with pc:=0} with pc:=0} rfl hCount hSource hOutput hSeparate
  have hMatrix := NLASourceWordNegation.negate_words_matrix _ _ source output rows cols hValue
  refine ⟨args.length+t+2,final,pair_trace args _ s final t he hh,by omega,?_,
    pair_prefix args s final output (by intro x hx;exact hm x (Or.inl hx)),
    pair_frame cutoff args hLow s final (by intro i hi';exact hi i (by omega)),
    pair_real_frame args s final (by intro i hi';exact hr i (by omega))⟩
  simpa only [run_memory] using hMatrix

end NLASourceRecoveryArrayCalls
