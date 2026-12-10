module

public import SpectralRegularisation.Implementation.StructuredWordPaddingProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredWordPaddingTrace
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredWordPaddingProgram

theorem padding_trace (n N source output : ℕ) (hSize : n ≤ N) (s : MachineState)
    (h : Inputs n N source output s) (hSeparate : source+n ≤ output) :
    ∃ ticks final, ChainExecution sources s ticks final ∧ ticks ≤ 6*n+4*(N-n)+22 ∧
      (∀ j<n, final.memory (output+j)=s.memory (source+j)) ∧
      (∀ j<N-n, final.memory (output+n+j)=0) ∧
      (∀ x, x<output ∨ output+N ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 18 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  let copyReady := run copyArguments {s with pc:=0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct copyArguments {s with pc:=0} rfl
  obtain ⟨hCount,hSource,hDest,hiArgs⟩ := copy_arguments n N source output s h
  obtain ⟨tCopy,copied,heCopy,hhCopy,hWords,hmCopy,hCountCopy,hiCopy,htCopy⟩ :=
    copyWordsProgram_correct n source output {copyReady with pc:=0} rfl hCount hSource hDest (Or.inr hSeparate)
  have hCopied : Inputs n N source output copied :=
    Inputs.transfer n N source output h (by intro i hi;exact (hiCopy i (by omega)).trans (hiArgs i hi))
  let zeroReady := run zeroArguments {copied with pc:=0}
  obtain ⟨heZeroArgs,hhZeroArgs,hpZeroArgs⟩ := program_correct zeroArguments {copied with pc:=0} rfl
  obtain ⟨hZeroCount,hZeroPointer,hiZeroArgs⟩ := zero_arguments n N source output copied hCopied
  obtain ⟨tZero,final,heZero,hhZero,hpZero,htZero,hwZero,hmZero,hCountZero,hPointer,hiZero,hrZero⟩ :=
    NLAMemoryZero.zeroProgram_correct (N-n) (output+n) {zeroReady with pc:=0} rfl hZeroCount hZeroPointer
  have hZero := ChainExecution.cons NLAMemoryZero.zeroProgram [] zeroReady final final tZero 0 heZero hhZero (ChainExecution.nil final)
  have hZeroArguments := ChainExecution.cons (program zeroArguments) [NLAMemoryZero.zeroProgram] copied zeroReady final 3 _ heZeroArgs hhZeroArgs hZero
  have hCopy := ChainExecution.cons copyWordsProgram _ copyReady copied final tCopy _ heCopy hhCopy hZeroArguments
  have hAll := ChainExecution.cons (program copyArguments) _ s copyReady final 4 _ heArgs hhArgs hCopy
  have hmArgs : copyReady.memory=s.memory := run_memory copyArguments _
  have hmZeroArgs : zeroReady.memory=copied.memory := run_memory zeroArguments _
  have hrCopy := NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 9 tCopy
    {copyReady with pc:=0} copied copy_real_writes heCopy
  refine ⟨tCopy+tZero+11,final,?_,by omega,?_,hwZero,?_,?_,?_⟩
  · convert hAll using 1 <;> first | rfl | omega
  · intro j hj
    apply (hmZero (output+j) (Or.inl (by omega))).trans
    change zeroReady.memory (output+j)=_
    rw [hmZeroArgs,hWords j hj,hmArgs]
  · intro x hx
    have hOutZero : x<output+n ∨ output+n+(N-n) ≤ x := by omega
    have hOutCopy : x<output ∨ output+n ≤ x := by omega
    exact (hmZero x hOutZero).trans ((congrFun hmZeroArgs x).trans ((hmCopy x hOutCopy).trans (congrFun hmArgs x)))
  · intro i hi
    exact (hiZero i (by omega)).trans ((hiZeroArgs i hi).trans ((hiCopy i (by omega)).trans (hiArgs i hi)))
  · intro i hi
    exact (hrZero i (by omega)).trans ((congrFun (run_reals zeroArguments _) i).trans
      ((hrCopy i hi).trans (congrFun (run_reals copyArguments _) i)))

end NLAStructuredWordPaddingTrace

