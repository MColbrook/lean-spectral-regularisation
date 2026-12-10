module

public import SpectralRegularisation.Implementation.StructuredInverseArbitraryTraceWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseArbitraryRoot
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseArbitraryProgram NLAStructuredInverseArbitraryTrace NLAStructuredInverseRawInput

theorem rootProgram_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (rootProgram scheme).length=programSize (sources scheme)+1 := by
  simp [rootProgram,chainCode_length,programSize]

/-- One fixed finite program executes the whole arbitrary-order structured
inverse from original ordinary arrays, including capacity, padding and crop.
Its explicit natural clock is honest for every width, including wide inputs. -/
theorem rootProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w a u v nodes output : ℕ) (hw : 1 ≤ w) (s : MachineState) (hpc : s.pc=0)
    (h : Inputs n w a u v nodes output s) (hRaw : RawInput n w a u v nodes s.memory) :
    ∃ ticks final, execute (rootProgram scheme) ticks s=some final ∧ Halted (rootProgram scheme) final ∧
      final.pc=programSize (sources scheme) ∧ ticks ≤ clock q R n w ∧
      readRect final.memory output n n*readRect s.memory a n n=1 ∧
      readRect s.memory a n n*readRect final.memory output n n=1 ∧
      (∃ stop, rawEnd n w a u v nodes output ≤ stop ∧
        ∀ x, (x<output ∨ output+2*n*n ≤ x) →
          (x<rawEnd n w a u v nodes output ∨ stop ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 7000 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hLeft,hRight,hm,hi,hr⟩ := root_trace scheme hq n w a u v nodes output hw s h hRaw
  have hNonempty : sources scheme≠[] := by simp [sources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize (sources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc:=0}=s := by rw [←hpc]
  rw [hStart] at he
  let final : MachineState := {result with pc:=programSize (sources scheme)}
  refine ⟨ticks,final,he,?_,rfl,ht,hLeft,hRight,hm,hi,hr⟩
  change (rootProgram scheme)[programSize (sources scheme)]?=some .halt
  rw [rootProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

theorem rootProgram_in_caller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (before after : Program) (stop : Instruction) (n w a u v nodes output : ℕ) (hw : 1 ≤ w)
    (s : MachineState) (hpc : s.pc=before.length)
    (h : Inputs n w a u v nodes output s) (hRaw : RawInput n w a u v nodes s.memory) :
    ∃ ticks final, execute (embedProgram before (rootProgram scheme) after stop) ticks s=some final ∧
      (embedProgram before (rootProgram scheme) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+programSize (sources scheme) ∧ ticks ≤ clock q R n w ∧
      readRect final.memory output n n*readRect s.memory a n n=1 ∧
      readRect s.memory a n n*readRect final.memory output n n=1 ∧
      (∃ finish, rawEnd n w a u v nodes output ≤ finish ∧
        ∀ x, (x<output ∨ output+2*n*n ≤ x) →
          (x<rawEnd n w a u v nodes output ∨ finish ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 7000 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  let input : MachineState := {s with pc:=0}
  have hInput : Inputs n w a u v nodes output input :=
    ⟨h.order,h.width,h.matrix_eq,h.left_eq,h.right_eq,h.nodes_eq,h.output_eq⟩
  obtain ⟨ticks,result,he,hh,hp,ht,hLeft,hRight,hm,hi,hr⟩ :=
    rootProgram_correct scheme hq n w a u v nodes output hw input rfl hInput hRaw
  have hStart : relocateState before.length input=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before (rootProgram scheme) after stop ticks input result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before (rootProgram scheme) after stop result hh,
    congrArg (before.length+·) hp,ht,hLeft,hRight,hm,hi,hr⟩

end NLAStructuredInverseArbitraryRoot
