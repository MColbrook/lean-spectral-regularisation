module

public import SpectralRegularisation.Implementation.RootAdoptionRootFramesWork
public import SpectralRegularisation.Implementation.RootInitialParametersExecutionWork
public import SpectralRegularisation.Implementation.RootLiteralInitialRootsWork

@[expose] public section

/-! Original literal inputs to the stronger-precision batch-reference root
auxiliary. The unchanged initializer produces every parameter and source
witness internally. The actual doubled-precision implicit root program is
then executed, retaining the original history, error, discriminant, scalar
words and clocks. This supplies root queries for later adoption; it does
not claim an adopted eigensystem, first selection, or the Main theorem. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralInitialAdoptionRoots
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootInitialReferenceController NLARootLiteralInitialReference
  NLAResolventTrueVectors NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

def sources (initialProgram : Program) : List Program :=
  [initialProgram,NLARootAdoptionRoot.rootProgram]

def size (initialProgram : Program) : ℕ := ((sources initialProgram).map List.length).sum

def program (initialProgram : Program) : Program :=
  chainCode (sources initialProgram) 0 (size initialProgram)++[.halt]

theorem program_halted (initialProgram : Program) (s : MachineState)
    (hp : s.pc=size initialProgram) : Halted (program initialProgram) s := by
  have h:=instruction_at_prefix (chainCode (sources initialProgram) 0 (size initialProgram)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,program,hp,size] using h

theorem parameter_words_pc_transfer {n : ℕ} {delta : ℝ} {s : MachineState} {p : Parameters}
    (h : NLARootInitialParameters.Words n delta s p) (pc : ℕ) :
    NLARootInitialParameters.Words n delta {s with pc:=pc} p := by
  exact h

theorem parameter_words {n : ℕ} {delta : ℝ} {s out : MachineState}
    {p : Parameters} (hWords : NLARootInitialParameters.Words n delta s p)
    (h : NLALocalIterationImplicitReference.Result
      (NLARootAdoptionPrecisionProgram.prepared {s with pc:=0}) out) :
    NLARootInitialParameters.Words n delta out p := by
  rcases hWords with ⟨hpN,hpD,hpL,hpDelta,hpR,hN,hDelta,hM,hK⟩
  have hL : out.indices 91010=s.indices 91010 :=
    (h.index_frame 91010 (by decide) (by decide) (by decide) (by decide)).trans
      (NLARootAdoptionRootFrames.prepared_index s 91010 (by decide) (by decide))
  exact ⟨hpN,hpD,hpL.trans hL.symm,hpDelta,
    hpR.trans (NLARootAdoptionRootFrames.reals h 106180 (by decide) (by decide)).symm,
    h.dimension.trans ((NLARootAdoptionRootFrames.prepared_index s 0 (by decide) (by decide)).trans hN),
    (NLARootAdoptionRootFrames.reals h 90000 (by decide) (by decide)).trans hDelta,
    (NLARootAdoptionRootFrames.high_indices h 107700 (by decide)).trans hM,
    (NLARootAdoptionRootFrames.high_indices h 107710 (by decide)).trans hK⟩

theorem exists_verified_literal_initial_adoption_roots {q R : ℕ}
    (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q) :
    ∃ (code : Program) (K : ℝ),0<K ∧
      ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),
        2 ≤ n → 0<delta → delta<1/2 → ‖A‖ ≤ 1 →
        ∃ (a b : ℕ) (reference final : MachineState) (D : SourceData n 1 1) (p : Parameters),
          execute code (a+1+(b+1+0)) (initialState n A delta)=some final ∧ Halted code final ∧
          InitialHistory n q R A delta reference ∧ SourceWords n final D ∧
          NLARootInitialParameters.Words n delta final p ∧ NLARootInitialParameters.Largest p ∧ D.H=H p ∧
          final.indices 0=n ∧ final.indices 1=1 ∧ final.registers 90000=delta ∧
          final.indices 107800=NLARootInitialPhasePolicy.initialDepth n ∧
          final.indices 107700=NLARootPhaseParameters.phaseM n (NLARootInitialPhasePolicy.initialDepth n) ∧
          final.indices 107710=NLARootPhaseParameters.phaseK n ∧
          NLARootLiteralInitialRoots.Spans n final ∧ Function.Injective D.eigenvals ∧
          (∀ i : Fin n,‖D.μ i‖ ≤ 2) ∧
          (∀ i : Fin n,‖NLAPolynomialDegree.readComplex final.memory (final.indices 96081) i.val-D.μ i‖ ≤
            eta p*(D.H⁻¹)^(100*n)) ∧
          (∀ i : Fin n,‖NLAPolynomialDegree.readComplex final.memory (final.indices 96081) i.val-D.μ i‖ ≤
            (D.H⁻¹)^(60*n)) ∧
          Function.Injective (fun i : Fin n=>NLAPolynomialDegree.readComplex final.memory (final.indices 96081) i.val) ∧
          (∀ i j : Fin n,NLAPolynomialDegree.readComplex final.memory (final.indices 96081) i.val≠D.eigenvals j) ∧
          final.indices 4500=2*NLALocalIterationRootPrecisionProgram.requestedBits p.n p.L ∧
          ‖D.B-A‖ < delta/3 ∧
          8*NLARootOldPoleReferenceDistance.paperG0 n delta ≤ ‖D.B.charpoly.discr‖ ∧
          (a:ℝ) ≤ K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 ∧
          (b:ℝ) ≤ NLARootAdoptionRoot.timeBudget {reference with pc:=0} ∧
          ((a+1+(b+1+0):ℕ):ℝ) ≤ K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12+
            NLARootAdoptionRoot.timeBudget {reference with pc:=0}+2 := by
  obtain ⟨initialProgram,K,hK,hInitial⟩:=
    NLARootInitialParameters.exists_verified_literal_initial_parameters scheme hq
  refine ⟨program initialProgram,K,hK,?_⟩
  intro n A delta hn hd hHalf hA
  obtain ⟨a,reference,D0,p,heI,hhI,hGeometry,hHistory,hWords,hParameters,hLargest,hOriginalH,
    hWidth,hDepth,hLevel,hError,hDiscr,hClockI⟩:=hInitial n A delta hn hd hHalf hA
  have hN : reference.indices 0=n := hParameters.2.2.2.2.2.1
  have hpN : p.n=n := hParameters.1
  have hpL : reference.indices 91010=p.L := hParameters.2.2.1.symm
  obtain ⟨b,root,D,heR,hhR,hpc,hResult,hBits,hClockR,hWordsRef,hB,hH,hGammaR,hGammaL,
    hNorm,hStrong,hAccuracy,hQueries,hAway⟩:=NLARootAdoptionMatchedSource.matched_roots
      reference hN D0 hWords hGeometry p hpN hpL hOriginalH
  obtain ⟨hWordsRoot,hNRoot,hWidthRoot,hFront⟩:=NLARootAdoptionRootFrames.source_words
    hN hWidth hGeometry D hWordsRef hResult
  have hSpans:=NLARootAdoptionRootFrames.source_spans hN hWidth hGeometry hResult
  have hParametersRoot:=parameter_words hParameters hResult
  have hDeltaRoot : root.registers 90000=delta := hParametersRoot.2.2.2.2.2.2.1
  have hNodeInjective : Function.Injective D.eigenvals :=
    NLARootInitialRootFrames.reference_injective D hWordsRoot (by rw [hDeltaRoot];exact hd)
  have hTrace : ChainExecution (sources initialProgram) (initialState n A delta)
      (a+1+(b+1+0)) root :=
    .cons _ _ (initialState n A delta) reference root a (b+1+0) heI hhI
      (.cons _ [] reference root root b 0 heR hhR (.nil root))
  have he:=NLARootChargedChainEndpoint.chain_executes (sources initialProgram) (size initialProgram)
    (by simp [sources]) (initialState n A delta) root (a+1+(b+1+0)) rfl hTrace
  let final : MachineState := {root with pc:=size initialProgram}
  have hWordsFinal : SourceWords n final D :=
    NLARootLiteralInitialRoots.words_pc_transfer hWordsRoot (size initialProgram)
  have hParametersFinal : NLARootInitialParameters.Words n delta final p :=
    parameter_words_pc_transfer hParametersRoot (size initialProgram)
  have hSpansFinal : NLARootLiteralInitialRoots.Spans n final :=
    NLARootLiteralInitialRoots.spans_pc_transfer hSpans (size initialProgram)
  refine ⟨a,b,reference,final,D,p,he,program_halted initialProgram final rfl,hHistory,hWordsFinal,
    hParametersFinal,hLargest,hH.trans hOriginalH,hNRoot,hWidthRoot,hDeltaRoot,?_,?_,?_,
    hSpansFinal,hNodeInjective,hNorm,hStrong,hAccuracy,hQueries,hAway,hBits,?_,?_,hClockI,hClockR,?_⟩
  · exact (NLARootAdoptionRootFrames.high_indices hResult 107800 (by decide)).trans hDepth
  · exact hParametersRoot.2.2.2.2.2.2.2.1
  · exact hParametersRoot.2.2.2.2.2.2.2.2
  · rw [hB];exact hError
  · rw [hB];exact hDiscr
  · push_cast
    linarith only [hClockI,hClockR]

end NLARootLiteralInitialAdoptionRoots
end
