module

public import SpectralRegularisation.Implementation.BrentKungGeneralExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungGeneralCaller
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungGeneralProgram NLABrentKungGeneralSetup NLABrentKungGeneralExecution
  NLABrentKungRawSaturationAlgebra NLABrentKungTraceFunctional

theorem generalProgram_length (backend : UniformBackend) (power : ℕ) :
    (generalProgram backend power).length=address backend power 8+1 := by
  rw [root_split backend power 8 (by decide)]
  have hAfter : afterBlocks backend power 8=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length backend power 8 (by decide)]
  rfl

theorem generalProgram_in_caller (before after : Program) (stop : Instruction) (backend : UniformBackend) (power NW NV NF wbase vbase fbase B : ℕ)
    (hPower : 0<power) (W v f : Polynomial ℂ) (hW : W ≠ 0)
    (hWSupport : W.degree<(NW : WithBot ℕ)) (hVSupport : v.degree<(NV : WithBot ℕ))
    (hFSupport : f.degree<(NF : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B) (hFBefore : fbase+2*NF ≤ B)
    (initial : MachineState) (hpc : initial.pc=before.length) (hInput : Inputs NW NV NF wbase vbase fbase B initial)
    (hWWords : ∀ i<NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i<NV,readComplex initial.memory vbase i=v.coeff i)
    (hFWords : ∀ i<NF,readComplex initial.memory fbase i=f.coeff i) :
    let M:=computedModulus W v
    let D:=computedDivisor W v
    ∃ roots : Fin M.natDegree → ℂ,M=rootPolynomial roots ∧ (∀ j,v.eval (roots j) ≠ 0) ∧
    ∃ ticks final,execute (embedProgram before (generalProgram backend power) after stop) ticks initial=some final ∧
      (embedProgram before (generalProgram backend power) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address backend power 8 ∧
      final.indices 0=outputCount W f v M.natDegree ∧
      (∀ i<outputCount W f v M.natDegree,
        readComplex final.memory (final.indices 16) i=(outputPolynomial W f v roots).coeff i) ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(outputCount W f v M.natDegree) ≤ final.indices 17 ∧
      (∀ x,x<B ∨ final.indices 17 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,30100 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ generalClock backend power NW NV NF W.natDegree D.natDegree M.natDegree := by
  let s : MachineState:={initial with pc:=0}
  have hInputs : Inputs NW NV NF wbase vbase fbase B s :=
    ⟨hInput.modulus_count,hInput.denominator_count,hInput.numerator_count,hInput.modulus,
      hInput.denominator,hInput.numerator,hInput.arena⟩
  obtain ⟨roots,hRoots,hNonzero,ticks,result,hRun,hHalt,hPc,hCount,hWords,hBase,hSpan,hMemory,hIndices,hReals,hClock⟩:=
    NLABrentKungGeneralExecution.generalProgram_correct backend power NW NV NF wbase vbase fbase B hPower W v f hW
      hWSupport hVSupport hFSupport hWBefore hVBefore hFBefore s rfl hInputs hWWords hVWords hFWords
  have hStart : relocateState before.length s=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute before (generalProgram backend power) after stop ticks s result hRun
  rw [hStart] at hTrace
  exact ⟨roots,hRoots,hNonzero,ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before (generalProgram backend power) after stop result hHalt,
    by change before.length+result.pc=before.length+address backend power 8;rw [hPc],
    hCount,hWords,hBase,hSpan,hMemory,hIndices,hReals,hClock⟩

end NLABrentKungGeneralCaller
end
