module

public import SpectralRegularisation.Implementation.SourceAuxiliaryTablesTraceWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceAuxiliaryTablesRoot
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLASourceAuxiliaryTablesProgram NLASourceAuxiliaryTablesTrace

theorem tablesProgram_correct (n left right : ℕ) (s : MachineState) (hpc : s.pc=0) (h : Inputs n left right s)
    (hSeparate : left+2*n ≤ right ∨ right+2*n ≤ left) :
    ∃ ticks final, execute tablesProgram ticks s=some final ∧ Halted tablesProgram final ∧
      final.pc=38 ∧ ticks ≤ 18*n+22 ∧
      (∀ j<n, final.memory (left+2*j)=8+(j:ℝ)/(n:ℝ) ∧ final.memory (left+2*j+1)=0) ∧
      (∀ j<n, final.memory (right+2*j)=12+(j:ℝ)/(n:ℝ) ∧ final.memory (right+2*j+1)=0) ∧
      (∀ x, (x<left ∨ left+2*n ≤ x) → (x<right ∨ right+2*n ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 18 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hLeft,hRight,hm,hi,hr⟩ := tables_trace n left right s h hSeparate
  have hNonempty : sources≠[] := by simp [sources]
  have hSize : programSize sources=38 := rfl
  have he := chainExecution_compile hTrace [] [.halt] (programSize sources)
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc:=0}=s := by rw [←hpc]
  rw [hStart] at he
  let final : MachineState := {result with pc:=programSize sources}
  refine ⟨ticks,final,he,?_,hSize,ht,hLeft,hRight,hm,hi,hr⟩
  change tablesProgram[programSize sources]?=some .halt
  rw [tablesProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

theorem tablesProgram_in_caller (before after : Program) (stop : Instruction)
    (n left right : ℕ) (s : MachineState) (hpc : s.pc=before.length) (h : Inputs n left right s)
    (hSeparate : left+2*n ≤ right ∨ right+2*n ≤ left) :
    ∃ ticks final, execute (embedProgram before tablesProgram after stop) ticks s=some final ∧
      (embedProgram before tablesProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+38 ∧ ticks ≤ 18*n+22 ∧
      (∀ j<n, final.memory (left+2*j)=8+(j:ℝ)/(n:ℝ) ∧ final.memory (left+2*j+1)=0) ∧
      (∀ j<n, final.memory (right+2*j)=12+(j:ℝ)/(n:ℝ) ∧ final.memory (right+2*j+1)=0) ∧
      (∀ x, (x<left ∨ left+2*n ≤ x) → (x<right ∨ right+2*n ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 18 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  let input : MachineState := {s with pc:=0}
  have hInput : Inputs n left right input := ⟨h.order,h.left_eq,h.right_eq⟩
  obtain ⟨ticks,result,he,hh,hp,ht,hLeft,hRight,hm,hi,hr⟩ :=
    tablesProgram_correct n left right input rfl hInput hSeparate
  have hStart : relocateState before.length input=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before tablesProgram after stop ticks input result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before tablesProgram after stop result hh,
    congrArg (before.length+·) hp,ht,hLeft,hRight,hm,hi,hr⟩

end NLASourceAuxiliaryTablesRoot
