module

public import SpectralRegularisation.Implementation.SourceRowStackProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceRowStackTrace
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceRowStackProgram NLAStructuredInverseRawInput NLARectangularCropRoot
  NLASourceStructuredGramAlgebra

theorem readRect_copied_words (before after : ℕ → ℝ) (source output rows cols : ℕ)
    (h : ∀ i<2*rows*cols, after (output+i)=before (source+i)) :
    readRect after output rows cols=readRect before source rows cols := by
  funext i j
  have hr := Nat.mul_le_mul_left cols (Nat.succ_le_of_lt i.isLt)
  have hc := j.isLt
  apply Complex.ext <;> dsimp [readRect]
  · exact h _ (by nlinarith)
  · simpa only [Nat.add_assoc] using h (2*(cols*i.val+j.val)+1) (by nlinarith)

/-- Ordinary copying actually forms [A;B], for arbitrary old output words.
Only source/output separation and ordinary five-word metadata are supplied. -/
theorem stack_trace (rows cols left right output : ℕ) (s : MachineState)
    (h : Inputs rows cols left right output s)
    (hLeft : left+wordCount rows cols ≤ output) (hRight : right+wordCount rows cols ≤ output) :
    ∃ ticks final, ChainExecution sources s ticks final ∧ ticks ≤ 24*rows*cols+28 ∧
      readRect final.memory output (rows+rows) cols=
        stackRows (readRect s.memory left rows cols) (readRect s.memory right rows cols) ∧
      Caches rows cols left right output final ∧
      (∀ x, x<output ∨ output+2*wordCount rows cols ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 7720 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  let allocated := run allocationArguments {s with pc:=0}
  obtain ⟨heAlloc,hhAlloc,hpAlloc⟩ := program_correct allocationArguments {s with pc:=0} rfl
  have h0 : Inputs rows cols left right output {s with pc:=0} :=
    ⟨h.rows_eq,h.cols_eq,h.left_eq,h.right_eq,h.output_eq⟩
  have hCache := allocation_values rows cols left right output {s with pc:=0} h0
  let firstReady := run firstArguments {allocated with pc:=0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct firstArguments {allocated with pc:=0} rfl
  obtain ⟨hCount,hSource,hDestination⟩ := first_arguments_values rows cols left right output {allocated with pc:=0}
    ⟨⟨hCache.rows_eq,hCache.cols_eq,hCache.left_eq,hCache.right_eq,hCache.output_eq⟩,
      hCache.count_eq,hCache.second_eq,hCache.zero⟩
  obtain ⟨tFirst,first,heFirst,hhFirst,hwFirst,hmFirst,hCountFirst,hiFirst,htFirst⟩ :=
    copyWordsProgram_correct (wordCount rows cols) left output {firstReady with pc:=0} rfl
      hCount hSource hDestination (Or.inr hLeft)
  have hFirstCache : Caches rows cols left right output first :=
    caches_transfer rows cols left right output hCache (by
      intro i hi
      exact (hiFirst i (by omega)).trans (arguments_high_frame firstArguments (Or.inl rfl) {allocated with pc:=0} i hi))
  have hFirstMemory : firstReady.memory=s.memory := by
    dsimp only [firstReady,allocated]
    rw [run_memory,run_memory]
  have hPrefixFirst (x : ℕ) (hx : x<output) : first.memory x=s.memory x :=
    (hmFirst x (Or.inl hx)).trans (congrFun hFirstMemory x)
  let lastReady := run lastArguments {first with pc:=0}
  obtain ⟨heLastArgs,hhLastArgs,hpLastArgs⟩ := program_correct lastArguments {first with pc:=0} rfl
  obtain ⟨hLastCount,hLastSource,hLastDestination⟩ := last_arguments_values rows cols left right output {first with pc:=0}
    ⟨⟨hFirstCache.rows_eq,hFirstCache.cols_eq,hFirstCache.left_eq,hFirstCache.right_eq,hFirstCache.output_eq⟩,
      hFirstCache.count_eq,hFirstCache.second_eq,hFirstCache.zero⟩
  obtain ⟨tLast,final,heLast,hhLast,hwLast,hmLast,hCountLast,hiLast,htLast⟩ :=
    copyWordsProgram_correct (wordCount rows cols) right (output+wordCount rows cols) {lastReady with pc:=0} rfl
      hLastCount hLastSource hLastDestination (Or.inr (by omega))
  have hLastMemory : lastReady.memory=first.memory := run_memory lastArguments _
  have hLeftWords (i : ℕ) (hi : i<wordCount rows cols) : final.memory (output+i)=s.memory (left+i) := by
    calc final.memory (output+i)=lastReady.memory (output+i) := hmLast _ (Or.inl (by omega))
         _=first.memory (output+i) := congrFun hLastMemory _
         _=firstReady.memory (left+i) := hwFirst i hi
         _=s.memory (left+i) := congrFun hFirstMemory _
  have hRightWords (i : ℕ) (hi : i<wordCount rows cols) :
      final.memory (output+wordCount rows cols+i)=s.memory (right+i) := by
    calc final.memory (output+wordCount rows cols+i)=lastReady.memory (right+i) := hwLast i hi
         _=first.memory (right+i) := congrFun hLastMemory _
         _=s.memory (right+i) := hPrefixFirst _ (by omega)
  have hLeftValue : readRect final.memory output rows cols=readRect s.memory left rows cols := by
    apply readRect_copied_words
    exact hLeftWords
  have hRightValue : readRect final.memory (output+2*rows*cols) rows cols=readRect s.memory right rows cols := by
    apply readRect_copied_words
    exact hRightWords
  have hStack := stackRows_of_readRect_parts final.memory output rows cols
    (readRect s.memory left rows cols) (readRect s.memory right rows cols) hLeftValue hRightValue
  have hFinalCache : Caches rows cols left right output final :=
    caches_transfer rows cols left right output hFirstCache (by
      intro i hi
      exact (hiLast i (by omega)).trans (arguments_high_frame lastArguments (Or.inr rfl) {first with pc:=0} i hi))
  have hTail := ChainExecution.cons copyWordsProgram [] lastReady final final tLast 0 heLast hhLast (ChainExecution.nil final)
  have hLastArgs := ChainExecution.cons (program lastArguments) _ first lastReady final 3 _ heLastArgs hhLastArgs hTail
  have hFirst := ChainExecution.cons copyWordsProgram _ firstReady first final tFirst _ heFirst hhFirst hLastArgs
  have hFirstArgs := ChainExecution.cons (program firstArguments) _ allocated firstReady final 3 _ heArgs hhArgs hFirst
  have hAll := ChainExecution.cons (program allocationArguments) _ s allocated final 5 _ heAlloc hhAlloc hFirstArgs
  have hrFirst := NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 9 tFirst
    {firstReady with pc:=0} first NLAStructuredWordPaddingProgram.copy_real_writes heFirst
  have hrLast := NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 9 tLast
    {lastReady with pc:=0} final NLAStructuredWordPaddingProgram.copy_real_writes heLast
  refine ⟨tFirst+tLast+16,final,?_,?_,hStack,hFinalCache,?_,?_,?_⟩
  · convert hAll using 1 <;> first | rfl | omega
  · dsimp [wordCount] at htFirst htLast
    nlinarith only [htFirst,htLast]
  · intro x hx
    have hLast : x<output+wordCount rows cols ∨ output+wordCount rows cols+wordCount rows cols ≤ x := by omega
    have hFirst : x<output ∨ output+wordCount rows cols ≤ x := by omega
    exact (hmLast x hLast).trans ((congrFun hLastMemory x).trans
      ((hmFirst x hFirst).trans (congrFun hFirstMemory x)))
  · intro i hi
    exact (hiLast i (by omega)).trans ((arguments_high_frame lastArguments (Or.inr rfl) {first with pc:=0} i (by omega)).trans
      ((hiFirst i (by omega)).trans ((arguments_high_frame firstArguments (Or.inl rfl) {allocated with pc:=0} i (by omega)).trans
        (allocation_high_frame {s with pc:=0} i hi))))
  · intro i hi
    exact (hrLast i hi).trans ((congrFun (run_reals lastArguments _) i).trans
      ((hrFirst i hi).trans ((congrFun (run_reals firstArguments _) i).trans (congrFun (run_reals allocationArguments _) i))))

end NLASourceRowStackTrace
