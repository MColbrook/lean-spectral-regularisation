module

public import SpectralRegularisation.Implementation.SourceGramTraceWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLASourceGramLayout NLASourceGramAllocation NLASourceGramProgram
  NLARectangularCropRoot NLAStructuredInverseRawInput NLASourceAuxiliaryNodeValues
  NLASourceStructuredGramAlgebra NLASourceGramTrace
open scoped ComplexConjugate

/-- ONE finite ordinary-input program computes the Gram matrix and the
exact width-doubled certificate needed by the structured inverse backend. -/
theorem gramProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w y u v anchor : ℕ) (s : MachineState) (hp : s.pc=0) (h : Inputs n w y u v anchor s)
    (hUnit : IsUnit (readRect s.memory y n n))
    (hDisp : diagonal (realNodes (auxiliary n 8))*readRect s.memory y n n-
      readRect s.memory y n n*diagonal (realNodes (auxiliary n 12))=
        readRect s.memory u n w*readRect s.memory v w n) :
    ∃ ticks final, execute (gramProgram scheme) ticks s=some final ∧ Halted (gramProgram scheme) final ∧
      final.pc=programSize (sources scheme) ∧ ticks ≤ clock q R n w y u v anchor ∧
      readRect final.memory (NLASourceGramLayout.gram n w y u v anchor) n n=(readRect s.memory y n n)ᴴ*readRect s.memory y n n ∧
      readRect final.memory (adjointY n w y u v anchor) n n=(readRect s.memory y n n)ᴴ ∧
      RawInput n (w+w) (NLASourceGramLayout.gram n w y u v anchor) (generatorLeft n w y u v anchor)
        (generatorRight n w y u v anchor) (rightNodes n w y u v anchor) final.memory ∧
      Caches n w y u v anchor final ∧
      (∀ x<base n w y u v anchor, final.memory x=s.memory x) ∧
      (∀ i, 8050 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hG,hAdj,hRaw,hCache,hm,hi,hr⟩ :=
    gram_trace scheme hq n w y u v anchor s h hUnit hDisp
  have hNonempty : sources scheme≠[] := List.cons_ne_nil _ _
  have he := chainExecution_compile hTrace [] [.halt] (programSize (sources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc:=0}=s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc:=programSize (sources scheme)}
  have hFinalCache : Caches n w y u v anchor final :=
    NLASourceGramSetup.cache_transfer _ _ _ _ _ _ hCache (by intro i hi;rfl)
  refine ⟨ticks,final,he,?_,rfl,ht,hG,hAdj,hRaw,hFinalCache,hm,hi,hr⟩
  change (gramProgram scheme)[programSize (sources scheme)]?=some .halt
  rw [gramProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

/-- The reached continuation is fetched and remains unexecuted. -/
theorem gramProgram_in_caller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (before after : Program) (stop : Instruction)
    (n w y u v anchor : ℕ) (s : MachineState) (hp : s.pc=before.length) (h : Inputs n w y u v anchor s)
    (hUnit : IsUnit (readRect s.memory y n n))
    (hDisp : diagonal (realNodes (auxiliary n 8))*readRect s.memory y n n-
      readRect s.memory y n n*diagonal (realNodes (auxiliary n 12))=
        readRect s.memory u n w*readRect s.memory v w n) :
    ∃ ticks final, execute (embedProgram before (gramProgram scheme) after stop) ticks s=some final ∧
      (embedProgram before (gramProgram scheme) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+programSize (sources scheme) ∧ ticks ≤ clock q R n w y u v anchor ∧
      readRect final.memory (NLASourceGramLayout.gram n w y u v anchor) n n=(readRect s.memory y n n)ᴴ*readRect s.memory y n n ∧
      readRect final.memory (adjointY n w y u v anchor) n n=(readRect s.memory y n n)ᴴ ∧
      RawInput n (w+w) (NLASourceGramLayout.gram n w y u v anchor) (generatorLeft n w y u v anchor)
        (generatorRight n w y u v anchor) (rightNodes n w y u v anchor) final.memory ∧
      Caches n w y u v anchor final ∧
      (∀ x<base n w y u v anchor, final.memory x=s.memory x) ∧
      (∀ i, 8050 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  let input : MachineState := {s with pc:=0}
  have hInput : Inputs n w y u v anchor input := ⟨h.order,h.width,h.y_eq,h.u_eq,h.v_eq,h.anchor_eq⟩
  obtain ⟨ticks,result,he,hh,hpResult,ht,hG,hAdj,hRaw,hCache,hm,hi,hr⟩ :=
    gramProgram_correct scheme hq n w y u v anchor input rfl hInput hUnit hDisp
  have hStart : relocateState before.length input=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have heCaller := embedProgram_execute before (gramProgram scheme) after stop ticks input result he
  rw [hStart] at heCaller
  have hFinalCache : Caches n w y u v anchor (relocateState before.length result) :=
    NLASourceGramSetup.cache_transfer _ _ _ _ _ _ hCache (by intro i hi;rfl)
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before (gramProgram scheme) after stop result hh,
    congrArg (before.length+·) hpResult,ht,hG,hAdj,hRaw,hFinalCache,hm,hi,hr⟩

end NLASourceGramRoot
