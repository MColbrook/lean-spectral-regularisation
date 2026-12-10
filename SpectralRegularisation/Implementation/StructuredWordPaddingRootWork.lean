module

public import SpectralRegularisation.Implementation.StructuredWordPaddingTraceWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredWordPaddingRoot
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLAStructuredWordPaddingProgram NLAStructuredWordPaddingTrace

theorem padProgram_correct (n N source output : ℕ) (hSize : n ≤ N) (s : MachineState)
    (hpc : s.pc=0) (h : Inputs n N source output s) (hSeparate : source+n ≤ output) :
    ∃ ticks final, execute padProgram ticks s=some final ∧ Halted padProgram final ∧
      final.pc=30 ∧ ticks ≤ 6*n+4*(N-n)+22 ∧
      (∀ j<n, final.memory (output+j)=s.memory (source+j)) ∧
      (∀ j<N-n, final.memory (output+n+j)=0) ∧
      (∀ x, x<output ∨ output+N ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 18 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hOld,hNew,hm,hi,hr⟩ := padding_trace n N source output hSize s h hSeparate
  have hNonempty : sources≠[] := by simp [sources]
  have hSizeCode : programSize sources=30 := rfl
  have he := chainExecution_compile hTrace [] [.halt] (programSize sources)
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc:=0}=s := by rw [←hpc]
  rw [hStart] at he
  let final : MachineState := {result with pc:=programSize sources}
  refine ⟨ticks,final,he,?_,hSizeCode,ht,hOld,hNew,hm,hi,hr⟩
  change padProgram[programSize sources]?=some .halt
  rw [padProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

theorem padProgram_in_caller (before after : Program) (stop : Instruction)
    (n N source output : ℕ) (hSize : n ≤ N) (s : MachineState)
    (hpc : s.pc=before.length) (h : Inputs n N source output s) (hSeparate : source+n ≤ output) :
    ∃ ticks final, execute (embedProgram before padProgram after stop) ticks s=some final ∧
      (embedProgram before padProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+30 ∧ ticks ≤ 6*n+4*(N-n)+22 ∧
      (∀ j<n, final.memory (output+j)=s.memory (source+j)) ∧
      (∀ j<N-n, final.memory (output+n+j)=0) ∧
      (∀ x, x<output ∨ output+N ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 18 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  let input : MachineState := {s with pc:=0}
  have hInput : Inputs n N source output input :=
    ⟨h.old_count,h.new_count,h.source_eq,h.output_eq⟩
  obtain ⟨ticks,result,he,hh,hp,ht,hOld,hNew,hm,hi,hr⟩ :=
    padProgram_correct n N source output hSize input rfl hInput hSeparate
  have hStart : relocateState before.length input=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before padProgram after stop ticks input result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before padProgram after stop result hh,
    congrArg (before.length+·) hp,ht,hOld,hNew,hm,hi,hr⟩

end NLAStructuredWordPaddingRoot

