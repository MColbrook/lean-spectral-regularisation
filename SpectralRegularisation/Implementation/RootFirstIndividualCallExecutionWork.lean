module

public import SpectralRegularisation.Implementation.RootFirstIndividualCallSetupWork

@[expose] public section

/-! Actual three-setter/two-transfer invocation of direction130. Source
spans, both inverse identities and gamma weights are derived from the
produced first-selection snapshot. No direction or successful trace is
an additional input. The reused kernel receives zero repeated credit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualCall
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

theorem call_program_halted (s : MachineState) (hp : s.pc=callSize) : Halted callProgram s := by
  have h:=instruction_at_prefix (chainCode callSources 0 callSize) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,callProgram,callSize,hp] using h

theorem call_execution (n : ℕ) (A : CMatrix n) (delta : ℝ) (seedProgram : Program)
    (p : NLARootLocalStagePotential.Parameters) (initial : MachineState)
    (h : NLARootLiteralFirstSelection.Result n A delta seedProgram p initial) :
    ∃ (kernelTicks k : ℕ) (kernelFinal : MachineState),
      execute callProgram (kernelTicks+5) {headerData initial with pc:=0}=
        some {kernelFinal with pc:=callSize} ∧
      Halted callProgram {kernelFinal with pc:=callSize} ∧
      execute NLAIndividualAllocatedDirectionsProgram.individualProgram kernelTicks (directionInput initial)=some kernelFinal ∧
      Halted NLAIndividualAllocatedDirectionsProgram.individualProgram kernelFinal ∧
      kernelTicks ≤ 20000*(n+1)^2 ∧
      NLAIndividualAllocatedDirections.Result (directionInput initial) kernelFinal k := by
  have hN:=h.reference.dimension
  subst n
  have hi:=direction_inputs_from_selection (initial.indices 0) A delta seedProgram p initial h
  have hn : 1 ≤ (directionInput initial).indices 0 := by
    rw [hi.dimension,←h.parameter_n]
    have:=p.order
    omega
  have hXY : NLAIndividualAllocatedDirectionsExecution.inputX (directionInput initial)*
      NLAIndividualAllocatedDirectionsExecution.inputY (directionInput initial)=1 := by
    unfold NLAIndividualAllocatedDirectionsExecution.inputX NLAIndividualAllocatedDirectionsExecution.inputY
    rw [hi.dimension]
    exact hi.inverse.1
  have hYX : NLAIndividualAllocatedDirectionsExecution.inputY (directionInput initial)*
      NLAIndividualAllocatedDirectionsExecution.inputX (directionInput initial)=1 := by
    unfold NLAIndividualAllocatedDirectionsExecution.inputX NLAIndividualAllocatedDirectionsExecution.inputY
    rw [hi.dimension]
    exact hi.inverse.2
  have hWeights : ∀ i,0 ≤ NLAIndividualAllocatedDirectionsExecution.inputWeights (directionInput initial) i := by
    unfold NLAIndividualAllocatedDirectionsExecution.inputWeights
    rw [hi.dimension]
    exact hi.nonnegative
  obtain ⟨tk,kernel,k,he,hh,ht,hResult⟩:=NLAIndividualAllocatedDirections.program_correct
    (directionInput initial) rfl hn
    (by simpa only [hi.dimension] using hi.x_span)
    (by simpa only [hi.dimension] using hi.w_span)
    (by simpa only [hi.dimension] using hi.weights_span) hXY hYX hWeights
  let prepared:=NLANaturalIndexCode.run setupAssignments {headerData initial with pc:=0}
  have hSetup:=setup_executes initial
  have hTail : ChainExecution [NLAIndividualAllocatedDirectionsProgram.individualProgram]
      prepared (tk+1+0) kernel := .cons _ [] prepared kernel kernel tk 0 he hh (.nil kernel)
  have hTrace : ChainExecution callSources {headerData initial with pc:=0} (3+1+(tk+1+0)) kernel :=
    .cons _ _ _ prepared kernel 3 _ hSetup.1 hSetup.2 hTail
  have hExec:=NLARootChargedChainEndpoint.chain_executes callSources callSize
    (by simp [callSources]) {headerData initial with pc:=0} kernel (3+1+(tk+1+0)) rfl hTrace
  refine ⟨tk,k,kernel,?_,call_program_halted _ rfl,he,hh,?_,hResult⟩
  · simpa only [callProgram,show 3+1+(tk+1+0)=tk+5 by omega] using hExec
  · simpa only [hi.dimension] using ht

end NLARootFirstIndividualCall
end

