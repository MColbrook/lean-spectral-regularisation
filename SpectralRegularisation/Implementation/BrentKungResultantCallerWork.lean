module

public import SpectralRegularisation.Implementation.BrentKungResultantExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungResultantCaller
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungGeneralProgram NLABrentKungGeneralSetup NLABrentKungGeneralRuntime

theorem resultantProgram_in_caller_seven (before after : Program) (stop : Instruction) (backend : UniformBackend) (NW NV NF wbase vbase fbase B : ℕ)
    (W v f : Polynomial ℂ) (hW : W ≠ 0) (n : ℕ) (hfNominal : f.natDegree ≤ n) (hvNominal : v.natDegree ≤ n)
    (hWSupport : W.degree<(NW : WithBot ℕ)) (hVSupport : v.degree<(NV : WithBot ℕ))
    (hFSupport : f.degree<(NF : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B) (hFBefore : fbase+2*NF ≤ B)
    (initial : MachineState) (hpc : initial.pc=before.length) (hInput : Inputs NW NV NF wbase vbase fbase B initial)
    (hWWords : ∀ i<NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i<NV,readComplex initial.memory vbase i=v.coeff i)
    (hFWords : ∀ i<NF,readComplex initial.memory fbase i=f.coeff i) :
    ∃ (g : Polynomial ℂ) (cScale : ℂ) (ticks : ℕ) (final : MachineState),cScale ≠ 0 ∧
      (∀ t : ℂ,W.resultant (f-C t*v) W.natDegree n=cScale*g.eval t) ∧
      execute (embedProgram before (generalProgram backend 7) after stop) ticks initial=some final ∧
      (embedProgram before (generalProgram backend 7) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address backend 7 8 ∧ 0<final.indices 0 ∧ final.indices 0 ≤ W.natDegree+1 ∧
      g.degree<(final.indices 0 : WithBot ℕ) ∧
      (∀ i<final.indices 0,readComplex final.memory (final.indices 16) i=g.coeff i) ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(final.indices 0) ≤ final.indices 17 ∧
      (∀ x,x<B ∨ final.indices 17 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,30100 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ clockConstant backend*majorant backend (rateSize NW NV NF W.natDegree) := by
  let s : MachineState:={initial with pc:=0}
  have hInputs : Inputs NW NV NF wbase vbase fbase B s :=
    ⟨hInput.modulus_count,hInput.denominator_count,hInput.numerator_count,hInput.modulus,
      hInput.denominator,hInput.numerator,hInput.arena⟩
  obtain ⟨g,c,ticks,result,hc,hResultant,hRun,hHalt,hPc,hCountPos,hCountBound,hSupport,hWords,hBase,hSpan,hMemory,hIndices,hReals,hClock⟩:=
    NLABrentKungResultantExecution.resultantProgram_seven_correct backend NW NV NF wbase vbase fbase B W v f hW n
      hfNominal hvNominal hWSupport hVSupport hFSupport hWBefore hVBefore hFBefore s rfl hInputs hWWords hVWords hFWords
  have hStart : relocateState before.length s=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute before (generalProgram backend 7) after stop ticks s result hRun
  rw [hStart] at hTrace
  exact ⟨g,c,ticks,relocateState before.length result,hc,hResultant,hTrace,
    embedProgram_halt_target before (generalProgram backend 7) after stop result hHalt,
    by change before.length+result.pc=before.length+address backend 7 8;rw [hPc],
    hCountPos,hCountBound,hSupport,hWords,hBase,hSpan,hMemory,hIndices,hReals,hClock⟩

end NLABrentKungResultantCaller
end
