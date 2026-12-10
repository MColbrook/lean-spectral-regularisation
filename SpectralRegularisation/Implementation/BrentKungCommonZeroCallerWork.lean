module

public import SpectralRegularisation.Implementation.BrentKungCommonZeroExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungCommonZeroCaller
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungCommonZeroProgram NLABrentKungCommonZeroSetup NLABrentKungCommonZeroAlgebra
  NLABrentKungCommonZeroExecution

theorem commonZeroProgram_length (power : ℕ) :
    (commonZeroProgram power).length=address power 5+1 := by
  rw [root_split power 5 (by decide)]
  have hAfter : afterBlocks power 5=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length power 5 (by decide)]
  rfl

theorem commonZeroProgram_in_caller (before after : Program) (stop : Instruction) (power NF e fbase dbase B : ℕ) (hPower : 0 < power)
    (f D : Polynomial ℂ) (hf : f.degree < (NF : WithBot ℕ))
    (hD : D.Monic) (hDegree : D.natDegree=e)
    (hFBefore : fbase+2*NF ≤ B) (hDBefore : dbase+2*(e+1) ≤ B)
    (initial : MachineState) (hpc : initial.pc=before.length) (hInput : Inputs NF e fbase dbase B initial)
    (hFWords : ∀ i < NF,readComplex initial.memory fbase i=f.coeff i)
    (hDWords : ∀ i < e+1,readComplex initial.memory dbase i=D.coeff i) :
    ∃ ticks final,execute (embedProgram before (commonZeroProgram power) after stop) ticks initial=some final ∧
      (embedProgram before (commonZeroProgram power) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address power 5 ∧
      final.indices 28090=(if 0<(commonGcd D f).natDegree then 1 else 0) ∧
      (final.indices 28090=1 ↔ ∃ z,D.IsRoot z ∧ f.IsRoot z) ∧
      (final.indices 28090=0 ↔ ¬∃ z,D.IsRoot z ∧ f.IsRoot z) ∧
      final.indices 0=(commonGcd D f).natDegree+1 ∧
      (commonGcd D f).Monic ∧
      (∀ i < (commonGcd D f).natDegree+1,
        readComplex final.memory (final.indices 15) i=(commonGcd D f).coeff i) ∧
      B ≤ final.indices 15 ∧
      final.indices 15+2*((commonGcd D f).natDegree+1) ≤ final.indices 18 ∧
      (∀ x,x < B ∨ final.indices 18 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,28200 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ commonClock power NF e := by
  let s : MachineState:={initial with pc:=0}
  have hInputs : Inputs NF e fbase dbase B s:=
    ⟨hInput.numerator_count,hInput.numerator,hInput.degree,hInput.divisor,hInput.arena⟩
  obtain ⟨ticks,result,hRun,hHalt,hPc,hFlag,hYes,hNo,hCount,hMonic,hWords,hBase,hSpan,hMemory,hIndices,hReals,hClock⟩:=
    NLABrentKungCommonZeroExecution.commonZeroProgram_correct power NF e fbase dbase B hPower
      f D hf hD hDegree hFBefore hDBefore s rfl hInputs hFWords hDWords
  have hStart : relocateState before.length s=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute before (commonZeroProgram power) after stop ticks s result hRun
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before (commonZeroProgram power) after stop result hHalt,
    by change before.length+result.pc=before.length+address power 5;rw [hPc],
    hFlag,hYes,hNo,hCount,hMonic,hWords,hBase,hSpan,hMemory,hIndices,hReals,hClock⟩

end NLABrentKungCommonZeroCaller
end
