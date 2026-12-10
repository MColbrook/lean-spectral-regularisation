module

public import SpectralRegularisation.Implementation.RootOldPoleInitialScalarMeaningWork

@[expose] public section

/-! Every scalar stage and compiler transfer is actually executed. The raw
boundary supplies only n,L,delta,r positivity, never computed parameters. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialScalar
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

theorem reset_pc_eq (initial : MachineState) (hp : initial.pc=0) :
    {initial with pc:=0}=initial := by cases initial;simp_all

theorem clock_bound (n ticks : ℕ) (hn : 1 ≤ n)
    (ht : ticks ≤ NLARootOldPoleParameterExecution.clock n) :
    48+20*(n*n)+1+(9+1+(ticks+1+(12+1+0))) ≤ 200*(n+1)^2 := by
  have hb:=NLARootOldPoleParameterSigma.parameter_clock_quadratic n hn
  nlinarith only [ht,hb,hn]

theorem scalarProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hn : 1 ≤ initial.indices 0) (hL : 1 ≤ initial.indices 91010)
    (hd : 0 < initial.registers 90000) (hr : 0 < initial.registers 106180) :
    ∃ ticks final,execute scalarProgram ticks initial=some final ∧ Halted scalarProgram final ∧
      ticks ≤ 200*(initial.indices 0+1)^2 ∧ Result initial final := by
  obtain ⟨scaled,heS,hhS,_,hS⟩:=
    NLARootOldPoleScaleExecution.scaleProgram_correct initial hp hn
  have hnS:1 ≤ scaled.indices 0 := by
    rw [hS.indices 0 (by decide) (by decide)]
    exact hn
  have hLS:1 ≤ scaled.indices 91010 := by
    rw [hS.indices 91010 (by decide) (by decide)]
    exact hL
  have hdS:0 < scaled.registers 90000 := by
    rw [hS.reals 90000 (by decide) (by decide)]
    exact hd
  have hrS:0 < scaled.registers 106180 := by
    rw [hS.reals 106180 (by decide) (by decide)]
    exact hr
  obtain ⟨radius,heE,hhE,_,hE⟩:=
    NLARootOldPoleEtaMinimum.etaMinimumProgram_correct {scaled with pc:=0} rfl hnS hLS hdS hrS
  have hnE:1 ≤ radius.indices 0 := by rw [congrFun hE.indices 0];exact hnS
  obtain ⟨ticks,parameters,heP,hhP,_,hP,htP⟩:=
    NLARootOldPoleParameterExecution.parameterProgram_correct {radius with pc:=0} rfl hnE
  have hnP:1 ≤ parameters.indices 106000 := by rw [hP.cached_dimension];exact hnE
  have heSigma:=NLARootOldPoleSigmaProgram.sigmaProgram_correct
    {parameters with pc:=0} rfl hnP hP.circle_power_positive
  let done:=NLARootOldPoleSigmaProgram.computed {parameters with pc:=0}
  have hTrace:ChainExecution sources initial
      (48+20*(initial.indices 0*initial.indices 0)+1+(9+1+(ticks+1+(12+1+0)))) done :=
    .cons _ _ initial scaled done _ _ (by simpa only [reset_pc_eq initial hp] using heS) hhS
      (.cons _ _ scaled radius done 9 _ heE hhE
        (.cons _ _ radius parameters done ticks _ heP hhP
          (.cons _ _ parameters done done 12 0 heSigma.1 heSigma.2 (.nil done))))
  have hResult:=result_from_stages hS hE hP
  have htOriginal:ticks ≤ NLARootOldPoleParameterExecution.clock (initial.indices 0) := by
    have hn0:radius.indices 0=initial.indices 0 :=
      (congrFun hE.indices 0).trans (hS.indices 0 (by decide) (by decide))
    simpa only [hn0] using htP
  exact ⟨_,{done with pc:=size},chain_executes hTrace hp,program_halted _ rfl,
    clock_bound _ _ hn htOriginal,result_pc_transfer hResult size⟩

end NLARootOldPoleInitialScalar
end
