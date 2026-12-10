module

public import SpectralRegularisation.Implementation.SourceRecoveryArrayCallsWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceRecoveryCopyCall
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceRecoveryProductCalls NLASourceGramCallTools NLARectangularCropRoot

theorem copy_call (cutoff : ℕ) (hCutoff : 7 ≤ cutoff)
    (args : List Assignment) (hLow : LowArguments cutoff args)
    (rows cols source output : ℕ) (s : MachineState)
    (hCount : (run args {s with pc:=0}).indices 0=2*rows*cols)
    (hSource : (run args {s with pc:=0}).indices 15=source)
    (hOutput : (run args {s with pc:=0}).indices 16=output)
    (hSeparate : output+2*rows*cols ≤ source ∨ source+2*rows*cols ≤ output) :
    ∃ ticks final, ChainExecution [program args,copyWordsProgram] s ticks final ∧
      ticks ≤ 6*(2*rows*cols)+6+args.length+2 ∧
      readRect final.memory output rows cols=readRect s.memory source rows cols ∧
      (∀ x<output, final.memory x=s.memory x) ∧
      (∀ i, cutoff ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨t,final,he,hh,hWords,hm,_,hi,ht⟩ :=
    copyWordsProgram_correct (2*rows*cols) source output
      {run args {s with pc:=0} with pc:=0} rfl hCount hSource hOutput hSeparate
  have hValue := NLASourceRowStackTrace.readRect_copied_words _ _ source output rows cols hWords
  have hr := NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 9 t
    {run args {s with pc:=0} with pc:=0} final NLAStructuredWordPaddingProgram.copy_real_writes he
  refine ⟨args.length+t+2,final,pair_trace args _ s final t he hh,by omega,?_,
    pair_prefix args s final output (by intro x hx;exact hm x (Or.inl hx)),
    pair_frame cutoff args hLow s final (by intro i hi';exact hi i (by omega)),
    pair_real_frame args s final (by intro i hi';exact hr i (by omega))⟩
  simpa only [run_memory] using hValue

end NLASourceRecoveryCopyCall
