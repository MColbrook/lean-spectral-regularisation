module

public import SpectralRegularisation.Implementation.RootFFTOverlapLoopWork
public import SpectralRegularisation.Implementation.RootFFTOverlapHeaderDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootFFTOverlapDecoder
open DeterministicSpectralRegularisation NLAToomWeightedAccumulate
open NLAUniformMatrixScheduler

theorem decoderSources_trace (L b source output : ℕ) (s : MachineState)
    (h : InputData L b source output s) :
    ∃ticks,∃f,ChainExecution decoderSources s ticks f ∧
      ticks ≤ 6*(L*b)+(L-1)*(44*b+15)+24 ∧
      Result L b source output s f := by
  obtain ⟨hCounter,hLimit,hOne,hSrcStride,hOutStride,hZero,hN,hBase⟩:=header_values h
  have heHeader:=header_execute {s with pc:=0} rfl
  change execute headerProgram 11 {s with pc:=0}=some (headerReady s) at heHeader
  obtain ⟨f,heFill,hhFill,hpcFill,hwFill,hmFill,hiFill,hrFill,hNFill,hBaseFill,
      hCountFill,hCursorFill⟩:=
    NLAComplexConstantFill.fillProgram_correct (L*b) output 0
      {headerReady s with pc:=0} rfl hN hBase (by rfl)
  have hLen : f.indices 65000=L :=
    (hiFill _ (by decide)).trans
      ((header_input_frame s _ (by decide) (by decide)).trans h.lengthWord)
  have heScalar:=scalar_execute {f with pc:=0} rfl (by
    change 0 < f.indices 65000
    rw [hLen]
    exact h.positive)
  change execute scalarProgram 4 {f with pc:=0}=some (scalarReady f) at heScalar
  have hValid : Valid L b source output s 0 {scalarReady f with pc:=0} := by
    apply initialized_valid h
    · intro i hi
      exact hiFill i (by omega)
    · intro j hj
      exact hwFill j hj
    · intro x hx
      have hx' : x < output ∨ output+2*(L*b) ≤ x := by
        simpa only [Nat.mul_assoc] using hx
      exact (hmFill x hx').trans (congrFun (header_memory s) x)
    · intro i hi
      exact (hiFill i (by omega)).trans (header_high s i hi)
    · intro r hr
      exact (congrFun hrFill r).trans (header_reals s r hr)
  obtain ⟨tl,g,heLoop,hhLoop,htLoop,hResult⟩:=
    loop_from_zero L b source output s {scalarReady f with pc:=0} hValid
  refine ⟨11+1+((6*(L*b)+4)+1+(4+1+(tl+1+0))),g,?_,?_,hResult⟩
  · unfold decoderSources
    refine ChainExecution.cons _ _ _ _ _ _ _ heHeader (header_halted s) ?_
    refine ChainExecution.cons _ _ _ _ _ _ _ heFill hhFill ?_
    refine ChainExecution.cons _ _ _ _ _ _ _ heScalar (scalar_halted f) ?_
    refine ChainExecution.cons _ _ _ _ _ _ _ heLoop hhLoop ?_
    exact ChainExecution.nil g
  · omega

theorem decoderProgram_length : decoderProgram.length=66 := by
  simp [decoderProgram,chainCode_length,decoderSources,programSize,
    headerProgram_length,scalarProgram_length,loopProgram_length,
    NLAComplexConstantFill.fillProgram]

theorem decoderProgram_correct (L b source output : ℕ) (s : MachineState)
    (hp : s.pc=0) (h : InputData L b source output s) :
    ∃ticks,∃f,execute decoderProgram ticks s=some f ∧
      Halted decoderProgram f ∧ f.pc=65 ∧
      ticks ≤ 100*L*(b+1) ∧ Result L b source output s f := by
  obtain ⟨ticks,g,ht,htBound,hResult⟩:=decoderSources_trace L b source output s h
  have hSize : programSize decoderSources=65 := by
    simp [programSize,decoderSources,headerProgram_length,scalarProgram_length,
      loopProgram_length,NLAComplexConstantFill.fillProgram]
  have he:=chainExecution_compile ht [] [.halt] (programSize decoderSources)
  change execute decoderProgram ticks {s with pc:=0}=some
    {g with pc:=if decoderSources=[] then 0 else programSize decoderSources} at he
  have hs : {s with pc:=0}=s := by cases s; simp_all
  have hFinal : (if decoderSources=[] then 0 else programSize decoderSources)=65 := by
    simp [decoderSources] at hSize ⊢
    exact hSize
  rw [hs,hFinal] at he
  refine ⟨ticks,{g with pc:=65},he,?_,rfl,?_,?_⟩
  · change decoderProgram[65]?=some .halt
    have hc : (chainCode decoderSources 0 (programSize decoderSources)).length=65 := by
      simpa only [programSize] using
        (chainCode_length decoderSources 0 (programSize decoderSources)).trans hSize
    unfold decoderProgram
    rw [←hc]
    simp
  · have hm:=Nat.mul_le_mul_right (44*b+15) (show L-1 ≤ L by omega)
    nlinarith [h.positive]
  · exact ⟨hResult.values,hResult.memoryFrame,hResult.indexFrame,hResult.realFrame⟩

end NLARootFFTOverlapDecoder
end
