module

public import SpectralRegularisation.Implementation.StructuredInverseDFSRootTraceWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSNodeModel
  NLAStructuredInverseDFSRootProgram NLAStructuredInverseDFSRootTrace

/-- The charged fixed standalone program includes metadata/constants setup and
the final root return guard. Level is a ghost witness of the dyadic order. -/
theorem rootProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (w level base cursor : ℕ) (hw : 1 ≤ w) (s : MachineState) (hpc : s.pc=0)
    (h : Inputs (2^level) w base cursor s) (hInput : NodeInput (2^level) w base s.memory)
    (hStack : cursor+3*level ≤ base) :
    ∃ ticks final, execute (rootProgram scheme) ticks s=some final ∧ Halted (rootProgram scheme) final ∧
      final.pc=programSize (sources scheme) ∧ ticks ≤ rootClock q R level w ∧
      readRect final.memory base (2^level) (2^level)*readRect s.memory base (2^level) (2^level)=1 ∧
      readRect s.memory base (2^level) (2^level)*readRect final.memory base (2^level) (2^level)=1 ∧
      (∃ stop, inputEnd (2^level) w base ≤ stop ∧
        ∀ x, (x < base ∨ stop ≤ x) → (x < cursor ∨ cursor+3*level ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hLeft,hRight,hm,hi,hr⟩ := root_trace scheme hq w level base cursor hw s h hInput hStack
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
    (before after : Program) (stop : Instruction) (w level base cursor : ℕ) (hw : 1 ≤ w)
    (s : MachineState) (hpc : s.pc=before.length) (h : Inputs (2^level) w base cursor s)
    (hInput : NodeInput (2^level) w base s.memory) (hStack : cursor+3*level ≤ base) :
    ∃ ticks final, execute (embedProgram before (rootProgram scheme) after stop) ticks s=some final ∧
      (embedProgram before (rootProgram scheme) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+programSize (sources scheme) ∧ ticks ≤ rootClock q R level w ∧
      readRect final.memory base (2^level) (2^level)*readRect s.memory base (2^level) (2^level)=1 ∧
      readRect s.memory base (2^level) (2^level)*readRect final.memory base (2^level) (2^level)=1 ∧
      (∃ finish, inputEnd (2^level) w base ≤ finish ∧
        ∀ x, (x < base ∨ finish ≤ x) → (x < cursor ∨ cursor+3*level ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  let source : MachineState := {s with pc:=0}
  have hSource : Inputs (2^level) w base cursor source :=
    ⟨h.dimension,h.width,h.base_eq,h.cursor_eq⟩
  obtain ⟨ticks,result,he,hh,hp,ht,hLeft,hRight,hm,hi,hr⟩ :=
    rootProgram_correct scheme hq w level base cursor hw source rfl hSource hInput hStack
  have hStart : relocateState before.length source=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before (rootProgram scheme) after stop ticks source result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before (rootProgram scheme) after stop result hh,
    congrArg (before.length+·) hp,ht,hLeft,hRight,hm,hi,hr⟩

end NLAStructuredInverseDFSRoot

