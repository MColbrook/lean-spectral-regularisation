module

public import SpectralRegularisation.Implementation.SourceYInverseTraceWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceYInverseRoot
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLASourceYInverseProgram NLASourceRecoveryLayout NLAStructuredInverseRawInput
  NLARectangularCropRoot NLASourceStructuredGramAlgebra NLASourceAuxiliaryNodeValues
open scoped ComplexConjugate

/-- ONE fixed program computes the inverse of the actual stored Y.
Its only matrix promises are invertibility and the original low-width
8+i/n,12+i/n displacement; all intermediate tables are computed. -/
theorem inverseProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w y u v anchor : ℕ) (hw : 1 ≤ w) (s : MachineState) (hp : s.pc=0)
    (h : NLASourceGramLayout.Inputs n w y u v anchor s)
    (hUnit : IsUnit (readRect s.memory y n n))
    (hDisp : diagonal (realNodes (auxiliary n 8))*readRect s.memory y n n-
      readRect s.memory y n n*diagonal (realNodes (auxiliary n 12))=
        readRect s.memory u n w*readRect s.memory v w n) :
    ∃ ticks final, execute (inverseProgram scheme) ticks s=some final ∧
      Halted (inverseProgram scheme) final ∧ final.pc=programSize (sources scheme) ∧
      ticks ≤ clock q R n w y u v anchor ∧
      readRect final.memory y n n*readRect s.memory y n n=1 ∧
      readRect s.memory y n n*readRect final.memory y n n=1 ∧
      Caches n w y u v anchor final ∧
      (∀ x, x<NLASourceGramLayout.base n w y u v anchor →
        (x<anchor ∨ anchor+2*n*n ≤ x) → (x<y ∨ y+2*n*n ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 9300 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hLeft,hRight,hCache,hm,hi,hr⟩ :=
    NLASourceYInverseTrace.inverse_trace scheme hq n w y u v anchor hw s h hUnit hDisp
  have hNonempty : sources scheme≠[] := by simp [sources,NLASourceGramInverseProgram.sources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize (sources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc:=0}=s := by rw [←hp]
  rw [hStart] at he
  let final : MachineState := {result with pc:=programSize (sources scheme)}
  have hFinalCache : Caches n w y u v anchor final :=
    NLASourceRecoveryCache.cache_transfer_high _ _ _ _ _ _ hCache (by intro i hi;rfl)
  refine ⟨ticks,final,he,?_,rfl,ht,hLeft,hRight,hFinalCache,hm,hi,hr⟩
  change (inverseProgram scheme)[programSize (sources scheme)]?=some .halt
  rw [inverseProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

/-- Actual arbitrary-caller execution with its continuation fetched and
unexecuted. Output is the original Y region, and the inverse identities refer
to the original ordinary input words. -/
theorem inverseProgram_in_caller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (before after : Program) (stop : Instruction)
    (n w y u v anchor : ℕ) (hw : 1 ≤ w) (s : MachineState) (hp : s.pc=before.length)
    (h : NLASourceGramLayout.Inputs n w y u v anchor s)
    (hUnit : IsUnit (readRect s.memory y n n))
    (hDisp : diagonal (realNodes (auxiliary n 8))*readRect s.memory y n n-
      readRect s.memory y n n*diagonal (realNodes (auxiliary n 12))=
        readRect s.memory u n w*readRect s.memory v w n) :
    ∃ ticks final, execute (embedProgram before (inverseProgram scheme) after stop) ticks s=some final ∧
      (embedProgram before (inverseProgram scheme) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+programSize (sources scheme) ∧
      ticks ≤ clock q R n w y u v anchor ∧
      readRect final.memory y n n*readRect s.memory y n n=1 ∧
      readRect s.memory y n n*readRect final.memory y n n=1 ∧
      Caches n w y u v anchor final ∧
      (∀ x, x<NLASourceGramLayout.base n w y u v anchor →
        (x<anchor ∨ anchor+2*n*n ≤ x) → (x<y ∨ y+2*n*n ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 9300 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  let input : MachineState := {s with pc:=0}
  have hInput : NLASourceGramLayout.Inputs n w y u v anchor input :=
    ⟨h.order,h.width,h.y_eq,h.u_eq,h.v_eq,h.anchor_eq⟩
  obtain ⟨ticks,result,he,hh,hpResult,ht,hLeft,hRight,hCache,hm,hi,hr⟩ :=
    inverseProgram_correct scheme hq n w y u v anchor hw input rfl hInput hUnit hDisp
  have hStart : relocateState before.length input=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have heCaller := embedProgram_execute before (inverseProgram scheme) after stop ticks input result he
  rw [hStart] at heCaller
  have hFinalCache : Caches n w y u v anchor (relocateState before.length result) :=
    NLASourceRecoveryCache.cache_transfer_high _ _ _ _ _ _ hCache (by intro i hi;rfl)
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before (inverseProgram scheme) after stop result hh,
    congrArg (before.length+·) hpResult,ht,hLeft,hRight,hFinalCache,hm,hi,hr⟩

end NLASourceYInverseRoot

