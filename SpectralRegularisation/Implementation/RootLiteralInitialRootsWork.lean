module

public import SpectralRegularisation.Implementation.RootLiteralInitialReferenceWork
public import SpectralRegularisation.Implementation.RootInitialRootHighFramesWork

@[expose] public section

/-! One fixed literal-input batch-reference and root-query auxiliary.
The old-pole initializer does not make its retained reference basis a
current eigensystem. Main must select using a current exact eigensystem,
and the candidate/adoption producer remains separate. This endpoint
retains the complete initialization history and actual queried words.
Its root cost is the exact address-dependent budget, not a new uniform
whole-iteration/cubic or Main claim. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralInitialRoots
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAPolynomialDegree
  NLARootInitialReferenceController NLARootLiteralInitialReference
  NLAResolventTrueVectors
open scoped Matrix.Norms.L2Operator

def sources (initialProgram : Program) : List Program :=
  [initialProgram,NLALocalIterationPreciseRootProgram.rootProgram]

def size (initialProgram : Program) : ℕ := ((sources initialProgram).map List.length).sum

def program (initialProgram : Program) : Program :=
  chainCode (sources initialProgram) 0 (size initialProgram)++[.halt]

def Spans (n : ℕ) (s : MachineState) : Prop :=
  s.indices 15+2*n ≤ s.indices 31 ∧ s.indices 16+2 ≤ s.indices 31 ∧
    s.indices 17+2*n ≤ s.indices 31 ∧ s.indices 19+2*(n*n) ≤ s.indices 31 ∧
    s.indices 20+2*(n*n) ≤ s.indices 31 ∧ s.indices 21+2*(n*n) ≤ s.indices 31 ∧
    s.indices 96081+2*n=s.indices 31

theorem program_halted (initialProgram : Program) (s : MachineState)
    (hp : s.pc=size initialProgram) : Halted (program initialProgram) s := by
  have h:=instruction_at_prefix (chainCode (sources initialProgram) 0 (size initialProgram)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,program,hp,size] using h

theorem words_pc_transfer {n : ℕ} {s : MachineState} {D : SourceData n 1 1}
    (h : SourceWords n s D) (pc : ℕ) : SourceWords n {s with pc:=pc} D := by
  exact h

theorem spans_pc_transfer {n : ℕ} {s : MachineState} (h : Spans n s) (pc : ℕ) :
    Spans n {s with pc:=pc} := by
  exact h

theorem exists_verified_literal_initial_roots {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (hq : 2 ≤ q) :
    ∃ (p : Program) (K : ℝ),0<K ∧
      ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),
        2 ≤ n → 0<delta → delta<1/2 → ‖A‖ ≤ 1 →
        ∃ (a b : ℕ) (reference final : MachineState) (D : SourceData n 1 1),
          execute p (a+1+(b+1+0)) (initialState n A delta)=some final ∧ Halted p final ∧
          InitialHistory n q R A delta reference ∧ SourceWords n final D ∧
          final.indices 0=n ∧ final.indices 1=1 ∧ final.registers 90000=delta ∧
          final.indices 107800=NLARootInitialPhasePolicy.initialDepth n ∧
          final.indices 107700=NLARootPhaseParameters.phaseM n (NLARootInitialPhasePolicy.initialDepth n) ∧
          final.indices 107710=NLARootPhaseParameters.phaseK n ∧ Spans n final ∧
          Function.Injective D.eigenvals ∧
          (∀ i : Fin n,‖NLAPolynomialDegree.readComplex final.memory (final.indices 96081) i.val-D.μ i‖ ≤ D.H⁻¹^(60*n)) ∧
          Function.Injective (fun i : Fin n=>NLAPolynomialDegree.readComplex final.memory (final.indices 96081) i.val) ∧
          (∀ (i j : Fin n),NLAPolynomialDegree.readComplex final.memory (final.indices 96081) i.val≠D.eigenvals j) ∧
          ‖D.B-A‖ < delta/3 ∧
          8*NLARootOldPoleReferenceDistance.paperG0 n delta ≤ ‖D.B.charpoly.discr‖ ∧
          (a:ℝ) ≤ K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 ∧
          (b:ℝ) ≤ NLALocalIterationPreciseRootProgram.timeBudget {reference with pc:=0} ∧
          ((a+1+(b+1+0):ℕ):ℝ) ≤ K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12+
            NLALocalIterationPreciseRootProgram.timeBudget {reference with pc:=0}+2 := by
  obtain ⟨initialProgram,K,hK,hInitial⟩:=
    NLARootLiteralInitialReference.exists_verified_literal_initial_reference_with_history scheme hq
  refine ⟨program initialProgram,K,hK,?_⟩
  intro n A delta hn hd hHalf hA
  obtain ⟨a,reference,D0,heI,hhI,hGeometry,hN,hWidth,hWords,hHistory,hDelta,hDepth,hM,hBatchK,
    hLevel,hError,hDiscr,hClockI⟩:=hInitial n A delta hn hd hHalf hA
  obtain ⟨b,root,D,heR,hhR,hResult,hClockR,hWordsRef,hB,hH,hGammaR,hGammaL,
    hAccuracy,hQueries,hAway⟩:=NLARootInitialMatchedRoots.matched_roots
      reference hN D0 hWords hGeometry
  obtain ⟨hWordsRoot,hNRoot,hWidthRoot,hFront⟩:=NLARootInitialRootFrames.source_words
    hN hWidth hGeometry D hWordsRef hResult
  have hSpans:=NLARootInitialRootFrames.source_spans hN hWidth hGeometry hResult
  have hDeltaRoot : root.registers 90000=delta :=
    (NLARootInitialRootHighFrames.reals hResult 90000 (by decide) (by decide)).trans hDelta
  have hNodeInjective : Function.Injective D.eigenvals :=
    NLARootInitialRootFrames.reference_injective D hWordsRoot (by rw [hDeltaRoot];exact hd)
  have hTrace : ChainExecution (sources initialProgram) (initialState n A delta)
      (a+1+(b+1+0)) root :=
    .cons _ _ (initialState n A delta) reference root a (b+1+0) heI hhI
      (.cons _ [] reference root root b 0 heR hhR (.nil root))
  have he:=NLARootChargedChainEndpoint.chain_executes (sources initialProgram) (size initialProgram)
    (by simp [sources]) (initialState n A delta) root (a+1+(b+1+0)) rfl hTrace
  let final:MachineState:={root with pc:=size initialProgram}
  have hWordsFinal : SourceWords n final D := words_pc_transfer hWordsRoot (size initialProgram)
  have hSpansFinal : Spans n final := spans_pc_transfer hSpans (size initialProgram)
  refine ⟨a,b,reference,final,D,he,program_halted initialProgram final rfl,hHistory,hWordsFinal,
    hNRoot,hWidthRoot,hDeltaRoot,?_,?_,?_,hSpansFinal,hNodeInjective,hAccuracy,hQueries,hAway,?_,?_,
    hClockI,hClockR,?_⟩
  · exact (NLARootInitialRootHighFrames.high_indices hResult 107800 (by decide)).trans hDepth
  · exact (NLARootInitialRootHighFrames.high_indices hResult 107700 (by decide)).trans hM
  · exact (NLARootInitialRootHighFrames.high_indices hResult 107710 (by decide)).trans hBatchK
  · rw [hB];exact hError
  · rw [hB];exact hDiscr
  · push_cast
    linarith only [hClockI,hClockR]

end NLARootLiteralInitialRoots
end
