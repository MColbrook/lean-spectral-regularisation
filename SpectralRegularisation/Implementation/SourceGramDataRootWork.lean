module

public import SpectralRegularisation.Implementation.SourceGramDataTraceWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramDataRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLASourceGramLayout NLASourceGramAllocation NLASourceGramProgram
  NLARectangularCropRoot NLAStructuredInverseRawInput NLASourceAuxiliaryNodeValues
  NLASourceStructuredGramAlgebra NLASourceGramDataTrace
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
      NLAStructuredNodeExtensionValues.nodeList final.memory (leftNodes n w y u v anchor) n=realNodes (auxiliary n 8) ∧
      NLAStructuredNodeExtensionValues.nodeList final.memory (rightNodes n w y u v anchor) n=realNodes (auxiliary n 12) ∧
      readRect final.memory (adjointU n w y u v anchor) w n=(readRect s.memory u n w)ᴴ ∧
      readRect final.memory (negativeAdjointV n w y u v anchor) n w= -(readRect s.memory v w n)ᴴ ∧
      RawInput n (w+w) (NLASourceGramLayout.gram n w y u v anchor) (generatorLeft n w y u v anchor)
        (generatorRight n w y u v anchor) (rightNodes n w y u v anchor) final.memory ∧
      Caches n w y u v anchor final ∧
      (∀ x<base n w y u v anchor, final.memory x=s.memory x) ∧
      (∀ i, 8050 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hG,hAdj,hASaved,hBSaved,hUSaved,hVSaved,hRaw,hCache,hm,hi,hr⟩ :=
    gram_data_trace scheme hq n w y u v anchor s h hUnit hDisp
  have hNonempty : sources scheme≠[] := List.cons_ne_nil _ _
  have he := chainExecution_compile hTrace [] [.halt] (programSize (sources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc:=0}=s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc:=programSize (sources scheme)}
  have hFinalCache : Caches n w y u v anchor final :=
    NLASourceGramSetup.cache_transfer _ _ _ _ _ _ hCache (by intro i hi;rfl)
  refine ⟨ticks,final,he,?_,rfl,ht,hG,hAdj,hASaved,hBSaved,hUSaved,hVSaved,hRaw,hFinalCache,hm,hi,hr⟩
  change (gramProgram scheme)[programSize (sources scheme)]?=some .halt
  rw [gramProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

end NLASourceGramDataRoot
