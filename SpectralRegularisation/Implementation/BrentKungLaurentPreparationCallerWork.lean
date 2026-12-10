module

public import SpectralRegularisation.Implementation.BrentKungLaurentPreparationExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentPreparationCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABrentKungLaurentPreparationProgram NLABrentKungLaurentPreparationExecution

theorem preparationProgram_length (radix : ℕ) :
    (preparationProgram radix).length=address radix 5+1 := by
  rw [root_split radix 5 (by decide)]
  have hAfter : afterBlocks radix 5=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 5 (by decide)]
  rfl

theorem preparationProgram_in_caller (before after : Program) (stop : Instruction)
    (radix e source B : ℕ) (hk : 2≤radix) (hBefore : source+2*(e+1)≤B)
    (M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (s : MachineState) (hpc : s.pc=before.length) (hE : s.indices 2800=e)
    (hSource : s.indices 2801=source) (hB : s.indices 2802=B)
    (hWords : ∀ i<e+1,readComplex s.memory source i=M.coeff i) :
    ∃ ticks final,execute (embedProgram before (preparationProgram radix) after stop) ticks s=some final ∧
      (embedProgram before (preparationProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address radix 5 ∧ ticks≤preparationClock radix e ∧
      e+1≤capacity e ∧ 0<capacity e ∧ capacity e<2*(e+1) ∧
      final.indices 0=capacity e ∧ final.indices 1=e+1 ∧
      final.indices 16=inverseBase e B ∧ final.indices 17=workspaceEnd radix e B ∧
      (∀ i<capacity e,readComplex final.memory (inverseBase e B) i=
        (NLANewtonReciprocal.inverseApprox M.reverse (Nat.clog 2 (e+1))).coeff i) ∧
      (∀ i<e+1,readComplex final.memory (inverseBase e B) i=
        (NLANewtonDivisionAlgebra.inverseAt M.reverse (e+1)).coeff i) ∧
      (∀ i<e+1,readComplex final.memory B i=M.reverse.coeff i) ∧
      (∀ i<e+1,readComplex final.memory source i=M.coeff i) ∧
      (∀ x,(x<B ∨ workspaceEnd radix e B≤x) → final.memory x=s.memory x) ∧
      (∀ r,2860≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  let start : MachineState := {s with pc := 0}
  obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hNP,hPositive,hUpper,hCount,hPrefix,hBase,hEnd,
      hFullInverse,hInverse,hReverse,hOriginal,hMemory,hIndices,hRegisters⟩ :=
    preparationProgram_correct radix e source B hk hBefore M hM hDegree start rfl hE hSource hB hWords
  have hStart : relocateState before.length start=s := by
    change {s with pc := before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before (preparationProgram radix) after stop ticks start result hRun
  rw [hStart] at hCall
  exact ⟨ticks,relocateState before.length result,hCall,
    embedProgram_halt_target before (preparationProgram radix) after stop result hHalt,
    congrArg (before.length+·) hPc,hClock,hNP,hPositive,hUpper,hCount,hPrefix,hBase,hEnd,
    hFullInverse,hInverse,hReverse,hOriginal,hMemory,hIndices,hRegisters⟩

end NLABrentKungLaurentPreparationCaller
