module

public import SpectralRegularisation.Implementation.StructuredNodeExtensionTraceWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredNodeExtensionRoot
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLAStructuredNodeExtensionProgram NLAStructuredNodeExtensionTrace

theorem extensionProgram_correct (n N source destination : ℕ) (hSize : n ≤ N) (s : MachineState)
    (hpc : s.pc=0) (h : Inputs n N source destination s) (hSeparate : source+2*n ≤ destination) :
    ∃ ticks final, execute extensionProgram ticks s=some final ∧ Halted extensionProgram final ∧
      final.pc=39 ∧ ticks ≤ 12*n+9*(N-n)+26 ∧
      (∀ j<2*n, final.memory (destination+j)=s.memory (source+j)) ∧
      (∀ j<N-n, final.memory (destination+2*(n+j))=(17:ℝ)+(n+j:ℕ) ∧
        final.memory (destination+2*(n+j)+1)=0) ∧
      (∀ x, x<destination ∨ destination+2*N ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 18 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hOld,hNew,hm,hi,hr⟩ := extension_trace n N source destination hSize s h hSeparate
  have hNonempty : sources≠[] := by simp [sources]
  have hSizeCode : programSize sources=39 := rfl
  have he := chainExecution_compile hTrace [] [.halt] (programSize sources)
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc:=0}=s := by rw [←hpc]
  rw [hStart] at he
  let final : MachineState := {result with pc:=programSize sources}
  refine ⟨ticks,final,he,?_,hSizeCode,ht,hOld,hNew,hm,hi,hr⟩
  change extensionProgram[programSize sources]?=some .halt
  rw [extensionProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

theorem extensionProgram_in_caller (before after : Program) (stop : Instruction)
    (n N source destination : ℕ) (hSize : n ≤ N) (s : MachineState)
    (hpc : s.pc=before.length) (h : Inputs n N source destination s) (hSeparate : source+2*n ≤ destination) :
    ∃ ticks final, execute (embedProgram before extensionProgram after stop) ticks s=some final ∧
      (embedProgram before extensionProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+39 ∧ ticks ≤ 12*n+9*(N-n)+26 ∧
      (∀ j<2*n, final.memory (destination+j)=s.memory (source+j)) ∧
      (∀ j<N-n, final.memory (destination+2*(n+j))=(17:ℝ)+(n+j:ℕ) ∧
        final.memory (destination+2*(n+j)+1)=0) ∧
      (∀ x, x<destination ∨ destination+2*N ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 18 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  let input : MachineState := {s with pc:=0}
  have hInput : Inputs n N source destination input :=
    ⟨h.old_count,h.new_count,h.source_eq,h.destination_eq⟩
  obtain ⟨ticks,result,he,hh,hp,ht,hOld,hNew,hm,hi,hr⟩ :=
    extensionProgram_correct n N source destination hSize input rfl hInput hSeparate
  have hStart : relocateState before.length input=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before extensionProgram after stop ticks input result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before extensionProgram after stop result hh,
    congrArg (before.length+·) hp,ht,hOld,hNew,hm,hi,hr⟩

end NLAStructuredNodeExtensionRoot

