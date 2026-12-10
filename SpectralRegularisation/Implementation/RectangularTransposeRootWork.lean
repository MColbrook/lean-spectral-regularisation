module

public import SpectralRegularisation.Implementation.RectangularTransposeFinishWork

@[expose] public section

noncomputable section
namespace NLARectangularTransposeRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLARectangularCropRoot NLARectangularConjugateTranspose NLARectangularTransposeFinish
open scoped ComplexConjugate

/-- One fixed ordinary-memory rectangular conjugate transpose. Zero dimensions,
arbitrary scratch and input/output aliases are included. The square-padding
overhead is charged explicitly. -/
theorem transposeProgram_correct (rows cols source output : ℕ) (s : MachineState)
    (hp : s.pc = 0) (h : Inputs rows cols source output s) :
    ∃ ticks final, execute transposeProgram ticks s = some final ∧ Halted transposeProgram final ∧
      final.pc = programSize sources ∧ ticks ≤ 80*(rows+cols+1)^2 ∧
      readRect final.memory output cols rows = (readRect s.memory source rows cols)ᴴ ∧
      Inputs rows cols source output final ∧
      (∀ x, (x < output ∨ output+2*rows*cols ≤ x) →
        (x < freshBase rows cols source output ∨ workspaceEnd rows cols source output ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1530 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,result,hTrace,ht,hValue,hInputs,hm,hi,hr⟩ := transpose_trace_complete rows cols source output s h
  have hNonempty : sources ≠ [] := by simp [sources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize sources)
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc := 0} = s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc := programSize sources}
  refine ⟨t,final,he,?_,rfl,ht,hValue,
    ⟨hInputs.rows_eq,hInputs.cols_eq,hInputs.source_eq,hInputs.output_eq⟩,hm,hi,hr⟩
  change transposeProgram[programSize sources]? = some .halt
  rw [transposeProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

theorem transposeProgram_in_caller (before after : Program) (stop : Instruction)
    (rows cols source output : ℕ) (s : MachineState)
    (hp : s.pc = before.length) (h : Inputs rows cols source output s) :
    ∃ ticks final, execute (embedProgram before transposeProgram after stop) ticks s = some final ∧
      (embedProgram before transposeProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+programSize sources ∧ ticks ≤ 80*(rows+cols+1)^2 ∧
      readRect final.memory output cols rows = (readRect s.memory source rows cols)ᴴ ∧
      Inputs rows cols source output final ∧
      (∀ x, (x < output ∨ output+2*rows*cols ≤ x) →
        (x < freshBase rows cols source output ∨ workspaceEnd rows cols source output ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1530 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let sourceState : MachineState := {s with pc := 0}
  have hSource : Inputs rows cols source output sourceState :=
    ⟨h.rows_eq,h.cols_eq,h.source_eq,h.output_eq⟩
  obtain ⟨t,result,he,hh,hpResult,ht,hValue,hInputs,hm,hi,hr⟩ := transposeProgram_correct rows cols source output sourceState rfl hSource
  have hStart : relocateState before.length sourceState = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hp]
  have heCaller := embedProgram_execute before transposeProgram after stop t sourceState result he
  rw [hStart] at heCaller
  exact ⟨t,relocateState before.length result,heCaller,
    embedProgram_halt_target before transposeProgram after stop result hh,
    congrArg (before.length+·) hpResult,ht,hValue,
    ⟨hInputs.rows_eq,hInputs.cols_eq,hInputs.source_eq,hInputs.output_eq⟩,hm,hi,hr⟩

end NLARectangularTransposeRoot
