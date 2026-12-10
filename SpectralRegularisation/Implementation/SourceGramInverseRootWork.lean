module

public import SpectralRegularisation.Implementation.SourceGramInverseTraceWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramInverseRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLASourceGramLayout NLASourceGramAllocation NLASourceGramInverseProgram
  NLARectangularCropRoot NLASourceAuxiliaryNodeValues NLASourceStructuredGramAlgebra
  NLASourceGramInverseTrace
open scoped ComplexConjugate

theorem inverseGramProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w y u v anchor : ℕ) (hw : 1 ≤ w) (s : MachineState) (hp : s.pc=0)
    (h : Inputs n w y u v anchor s) (hUnit : IsUnit (readRect s.memory y n n))
    (hDisp : diagonal (realNodes (auxiliary n 8))*readRect s.memory y n n-
      readRect s.memory y n n*diagonal (realNodes (auxiliary n 12))=
        readRect s.memory u n w*readRect s.memory v w n) :
    ∃ ticks final, execute (inverseGramProgram scheme) ticks s=some final ∧ Halted (inverseGramProgram scheme) final ∧
      final.pc=programSize (sources scheme) ∧ ticks ≤ clock q R n w y u v anchor ∧
      readRect final.memory anchor n n*((readRect s.memory y n n)ᴴ*readRect s.memory y n n)=1 ∧
      ((readRect s.memory y n n)ᴴ*readRect s.memory y n n)*readRect final.memory anchor n n=1 ∧
      readRect final.memory (adjointY n w y u v anchor) n n=(readRect s.memory y n n)ᴴ ∧
      Caches n w y u v anchor final ∧
      (∀ x, x<base n w y u v anchor → (x<anchor ∨ anchor+2*n*n ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 8050 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hLeft,hRight,hAdj,hCache,hm,hi,hr⟩ :=
    inverse_gram_trace scheme hq n w y u v anchor hw s h hUnit hDisp
  have hNonempty : sources scheme≠[] := List.cons_ne_nil _ _
  have he := chainExecution_compile hTrace [] [.halt] (programSize (sources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc:=0}=s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc:=programSize (sources scheme)}
  have hFinalCache : Caches n w y u v anchor final :=
    NLASourceGramSetup.cache_transfer _ _ _ _ _ _ hCache (by intro i hi;rfl)
  refine ⟨ticks,final,he,?_,rfl,ht,hLeft,hRight,hAdj,hFinalCache,hm,hi,hr⟩
  change (inverseGramProgram scheme)[programSize (sources scheme)]?=some .halt
  rw [inverseGramProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

/-- A complete ordinary-input inverse-Gram caller, including construction
of the Gram and all ordinary-array inverse preprocessing. The final recovery
product with Yᴴ is a subsequent obligation. -/
theorem inverseGramProgram_in_caller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (before after : Program) (stop : Instruction)
    (n w y u v anchor : ℕ) (hw : 1 ≤ w) (s : MachineState) (hp : s.pc=before.length)
    (h : Inputs n w y u v anchor s) (hUnit : IsUnit (readRect s.memory y n n))
    (hDisp : diagonal (realNodes (auxiliary n 8))*readRect s.memory y n n-
      readRect s.memory y n n*diagonal (realNodes (auxiliary n 12))=
        readRect s.memory u n w*readRect s.memory v w n) :
    ∃ ticks final, execute (embedProgram before (inverseGramProgram scheme) after stop) ticks s=some final ∧
      (embedProgram before (inverseGramProgram scheme) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+programSize (sources scheme) ∧ ticks ≤ clock q R n w y u v anchor ∧
      readRect final.memory anchor n n*((readRect s.memory y n n)ᴴ*readRect s.memory y n n)=1 ∧
      ((readRect s.memory y n n)ᴴ*readRect s.memory y n n)*readRect final.memory anchor n n=1 ∧
      readRect final.memory (adjointY n w y u v anchor) n n=(readRect s.memory y n n)ᴴ ∧
      Caches n w y u v anchor final ∧
      (∀ x, x<base n w y u v anchor → (x<anchor ∨ anchor+2*n*n ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 8050 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  let input : MachineState := {s with pc:=0}
  have hInput : Inputs n w y u v anchor input := ⟨h.order,h.width,h.y_eq,h.u_eq,h.v_eq,h.anchor_eq⟩
  obtain ⟨ticks,result,he,hh,hpResult,ht,hLeft,hRight,hAdj,hCache,hm,hi,hr⟩ :=
    inverseGramProgram_correct scheme hq n w y u v anchor hw input rfl hInput hUnit hDisp
  have hStart : relocateState before.length input=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have heCaller := embedProgram_execute before (inverseGramProgram scheme) after stop ticks input result he
  rw [hStart] at heCaller
  have hFinalCache : Caches n w y u v anchor (relocateState before.length result) :=
    NLASourceGramSetup.cache_transfer _ _ _ _ _ _ hCache (by intro i hi;rfl)
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before (inverseGramProgram scheme) after stop result hh,
    congrArg (before.length+·) hpResult,ht,hLeft,hRight,hAdj,hFinalCache,hm,hi,hr⟩

end NLASourceGramInverseRoot
