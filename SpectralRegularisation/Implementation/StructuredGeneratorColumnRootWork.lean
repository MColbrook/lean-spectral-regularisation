module

public import SpectralRegularisation.Implementation.StructuredGeneratorColumnTraceWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredGeneratorColumnRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredGeneratorColumnProgram NLAStructuredGeneratorColumnTrace

theorem columnProgram_length : columnProgram.length=programSize sources+1 := by
  simp [columnProgram,chainCode_length,programSize]

/-- The code is fixed before the dimensions, addresses and ordinary arrays.
Its quadratic transpose overhead is included explicitly in the clock. -/
theorem columnProgram_correct (n N w source output : ℕ) (hN : n ≤ N) (s : MachineState)
    (hpc : s.pc=0) (h : Inputs n N w source output s) :
    ∃ ticks final, execute columnProgram ticks s=some final ∧ Halted columnProgram final ∧
      final.pc=programSize sources ∧ ticks ≤ clock n N w ∧
      readRect final.memory output w N=
        NLAStructuredInversePaddingDisplacement.paddedV n N w hN (readRect s.memory source w n) ∧
      (∀ x, x<output ∨ finish n N w source output ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6600 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hValue,hm,hi,hr⟩ := column_trace n N w source output hN s h
  have hNonempty : sources≠[] := by simp [sources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize sources)
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc:=0}=s := by rw [←hpc]
  rw [hStart] at he
  let final : MachineState := {result with pc:=programSize sources}
  refine ⟨ticks,final,he,?_,rfl,ht,hValue,hm,hi,hr⟩
  change columnProgram[programSize sources]?=some .halt
  rw [columnProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

theorem columnProgram_in_caller (before after : Program) (stop : Instruction)
    (n N w source output : ℕ) (hN : n ≤ N) (s : MachineState)
    (hpc : s.pc=before.length) (h : Inputs n N w source output s) :
    ∃ ticks final, execute (embedProgram before columnProgram after stop) ticks s=some final ∧
      (embedProgram before columnProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+programSize sources ∧ ticks ≤ clock n N w ∧
      readRect final.memory output w N=
        NLAStructuredInversePaddingDisplacement.paddedV n N w hN (readRect s.memory source w n) ∧
      (∀ x, x<output ∨ finish n N w source output ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6600 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  let input : MachineState := {s with pc:=0}
  have hInput : Inputs n N w source output input :=
    ⟨h.old_rows,h.new_rows,h.width,h.source_eq,h.output_eq⟩
  obtain ⟨ticks,result,he,hh,hp,ht,hValue,hm,hi,hr⟩ :=
    columnProgram_correct n N w source output hN input rfl hInput
  have hStart : relocateState before.length input=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before columnProgram after stop ticks input result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before columnProgram after stop result hh,
    congrArg (before.length+·) hp,ht,hValue,hm,hi,hr⟩

end NLAStructuredGeneratorColumnRoot
