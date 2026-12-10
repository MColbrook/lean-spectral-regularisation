module

public import SpectralRegularisation.Implementation.SourceRowStackTraceWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceRowStackRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLASourceRowStackProgram NLASourceRowStackTrace NLARectangularCropRoot NLASourceStructuredGramAlgebra

theorem stackProgram_correct (rows cols left right output : ℕ) (s : MachineState) (hp : s.pc=0)
    (h : Inputs rows cols left right output s)
    (hLeft : left+wordCount rows cols ≤ output) (hRight : right+wordCount rows cols ≤ output) :
    ∃ ticks final, execute stackProgram ticks s=some final ∧ Halted stackProgram final ∧
      final.pc=38 ∧ ticks ≤ 24*rows*cols+28 ∧
      readRect final.memory output (rows+rows) cols=
        stackRows (readRect s.memory left rows cols) (readRect s.memory right rows cols) ∧
      Caches rows cols left right output final ∧
      (∀ x, x<output ∨ output+2*wordCount rows cols ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 7720 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hValue,hCache,hm,hi,hr⟩ := stack_trace rows cols left right output s h hLeft hRight
  have hNonempty : sources≠[] := List.cons_ne_nil _ _
  have he := chainExecution_compile hTrace [] [.halt] (programSize sources)
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc:=0}=s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc:=programSize sources}
  have hFinalCache : Caches rows cols left right output final :=
    ⟨⟨hCache.rows_eq,hCache.cols_eq,hCache.left_eq,hCache.right_eq,hCache.output_eq⟩,
      hCache.count_eq,hCache.second_eq,hCache.zero⟩
  refine ⟨ticks,final,he,?_,rfl,ht,hValue,hFinalCache,hm,hi,hr⟩
  change stackProgram[programSize sources]?=some .halt
  rw [stackProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

/-- The reached continuation is fetched but remains unexecuted. -/
theorem stackProgram_in_caller (before after : Program) (stop : Instruction)
    (rows cols left right output : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (h : Inputs rows cols left right output s)
    (hLeft : left+wordCount rows cols ≤ output) (hRight : right+wordCount rows cols ≤ output) :
    ∃ ticks final, execute (embedProgram before stackProgram after stop) ticks s=some final ∧
      (embedProgram before stackProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+38 ∧ ticks ≤ 24*rows*cols+28 ∧
      readRect final.memory output (rows+rows) cols=
        stackRows (readRect s.memory left rows cols) (readRect s.memory right rows cols) ∧
      Caches rows cols left right output final ∧
      (∀ x, x<output ∨ output+2*wordCount rows cols ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 7720 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  let input : MachineState := {s with pc:=0}
  have hInput : Inputs rows cols left right output input :=
    ⟨h.rows_eq,h.cols_eq,h.left_eq,h.right_eq,h.output_eq⟩
  obtain ⟨ticks,result,he,hh,hpResult,ht,hValue,hCache,hm,hi,hr⟩ :=
    stackProgram_correct rows cols left right output input rfl hInput hLeft hRight
  have hStart : relocateState before.length input=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have heCaller := embedProgram_execute before stackProgram after stop ticks input result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before stackProgram after stop result hh,
    congrArg (before.length+·) hpResult,ht,hValue,
    ⟨⟨hCache.rows_eq,hCache.cols_eq,hCache.left_eq,hCache.right_eq,hCache.output_eq⟩,
      hCache.count_eq,hCache.second_eq,hCache.zero⟩,hm,hi,hr⟩

end NLASourceRowStackRoot
