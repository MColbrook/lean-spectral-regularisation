module

public import SpectralRegularisation.Implementation.SourceGramThinTraceWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramThinRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLASourceGramThinProgram NLASourceGramThinTrace NLARectangularCropRoot
open scoped ComplexConjugate

/-- ONE ordinary-input finite program forms the adjoint of U and then UᴴY,
with all setup/call transfers charged. No generator-product witness is input. -/
theorem thinProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w y u adjoint product : ℕ) (s : MachineState) (hp : s.pc=0)
    (h : Inputs n w y u adjoint product s)
    (hY : y+2*n*n ≤ adjoint) (hU : u+2*n*w ≤ adjoint)
    (hLater : adjoint+2*w*n ≤ product) :
    ∃ ticks final, execute (thinProgram scheme) ticks s=some final ∧ Halted (thinProgram scheme) final ∧
      final.pc=programSize (sources scheme) ∧ ticks ≤ clock q R n w ∧
      readRect final.memory adjoint w n=(readRect s.memory u n w)ᴴ ∧
      readRect final.memory product w n=(readRect s.memory u n w)ᴴ*readRect s.memory y n n ∧
      Inputs n w y u adjoint product final ∧
      readRect final.memory y n n=readRect s.memory y n n ∧
      readRect final.memory u n w=readRect s.memory u n w ∧
      (∀ x<adjoint, final.memory x=s.memory x) ∧
      (∀ i, 7520 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hAdjoint,hProduct,hInput,hYValue,hUValue,hm,hi,hr⟩ :=
    thin_trace scheme hq n w y u adjoint product s h hY hU hLater
  have hNonempty : sources scheme≠[] := List.cons_ne_nil _ _
  have he := chainExecution_compile hTrace [] [.halt] (programSize (sources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc:=0}=s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc:=programSize (sources scheme)}
  have hFinalInput : Inputs n w y u adjoint product final :=
    ⟨hInput.order,hInput.width,hInput.y_eq,hInput.u_eq,hInput.adjoint_eq,hInput.product_eq⟩
  refine ⟨ticks,final,he,?_,rfl,ht,hAdjoint,hProduct,hFinalInput,hYValue,hUValue,hm,hi,hr⟩
  change (thinProgram scheme)[programSize (sources scheme)]?=some .halt
  rw [thinProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

theorem thinProgram_in_caller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (before after : Program) (stop : Instruction)
    (n w y u adjoint product : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (h : Inputs n w y u adjoint product s)
    (hY : y+2*n*n ≤ adjoint) (hU : u+2*n*w ≤ adjoint)
    (hLater : adjoint+2*w*n ≤ product) :
    ∃ ticks final, execute (embedProgram before (thinProgram scheme) after stop) ticks s=some final ∧
      (embedProgram before (thinProgram scheme) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+programSize (sources scheme) ∧ ticks ≤ clock q R n w ∧
      readRect final.memory adjoint w n=(readRect s.memory u n w)ᴴ ∧
      readRect final.memory product w n=(readRect s.memory u n w)ᴴ*readRect s.memory y n n ∧
      Inputs n w y u adjoint product final ∧
      readRect final.memory y n n=readRect s.memory y n n ∧
      readRect final.memory u n w=readRect s.memory u n w ∧
      (∀ x<adjoint, final.memory x=s.memory x) ∧
      (∀ i, 7520 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  let input : MachineState := {s with pc:=0}
  have hInput : Inputs n w y u adjoint product input :=
    ⟨h.order,h.width,h.y_eq,h.u_eq,h.adjoint_eq,h.product_eq⟩
  obtain ⟨ticks,result,he,hh,hpResult,ht,hAdjoint,hProduct,hFinalInput,hYValue,hUValue,hm,hi,hr⟩ :=
    thinProgram_correct scheme hq n w y u adjoint product input rfl hInput hY hU hLater
  have hStart : relocateState before.length input=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have heCaller := embedProgram_execute before (thinProgram scheme) after stop ticks input result he
  rw [hStart] at heCaller
  refine ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before (thinProgram scheme) after stop result hh,
    congrArg (before.length+·) hpResult,ht,hAdjoint,hProduct,?_,hYValue,hUValue,hm,hi,hr⟩
  exact ⟨hFinalInput.order,hFinalInput.width,hFinalInput.y_eq,hFinalInput.u_eq,
    hFinalInput.adjoint_eq,hFinalInput.product_eq⟩

end NLASourceGramThinRoot
