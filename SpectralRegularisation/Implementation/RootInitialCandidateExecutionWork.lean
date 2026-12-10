module

public import SpectralRegularisation.Implementation.RootInitialCandidateInputsWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateExecutionWork

@[expose] public section

/-! Actual fixed metadata/cofactor/full-vector composition for the initial
rank-one reference. This is a full-vector producer at a reference change;
its honest existing clock is not the accelerated inner norm-estimator rate.
All cofactor/vector traces and source guards are constructed internally. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialCandidateExecution
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootInitialCandidateMarshal NLARootInitialCandidateInputs
  NLARootLiteralInitialRoots NLARootInitialReferenceController NLAResolventTrueVectors

theorem result_output_pc {n r s lambda Q F S z X W B q R : ℕ}
    {scheme : NLAFixedRankMatrix.Scheme q R} {initial final : MachineState}
    (h : NLALocalIterationCandidateData.Result scheme n r s lambda Q F S z X W B initial final)
    (pc : ℕ) :
    NLALocalIterationCandidateData.Result scheme n r s lambda Q F S z X W B initial {final with pc:=pc} :=
  {h with cached:={h.cached with}}

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [marshalProgram,NLALocalIterationCandidateProgram.candidateProgram scheme]

def size {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ :=
  ((sources scheme).map List.length).sum

def candidateProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (size scheme)++[.halt]

theorem program_halted {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hp : s.pc=size scheme) : Halted (candidateProgram scheme) s := by
  have h:=instruction_at_prefix (chainCode (sources scheme) 0 (size scheme)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,candidateProgram,hp,size] using h

theorem produces_candidates {n q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (s : MachineState) (hp : s.pc=0) (hn : s.indices 0=n) (hSpans : Spans n s)
    (D : SourceData n 1 1) (hWords : SourceWords n s D) (hNodes : Function.Injective D.eigenvals)
    (hQueries : Function.Injective (fun i : Fin n=>
      NLAPolynomialDegree.readComplex s.memory (s.indices 96081) i.val))
    (hAway : ∀ i j : Fin n,
      NLAPolynomialDegree.readComplex s.memory (s.indices 96081) i.val ≠ D.eigenvals j) :
    ∃ ticks final,execute (candidateProgram scheme) ticks s=some final ∧
      Halted (candidateProgram scheme) final ∧ final.pc=size scheme ∧
      NLALocalIterationCandidateData.Result scheme n 1 1 (s.indices 15) (s.indices 17)
        (s.indices 16) (s.indices 17) (s.indices 96081) (s.indices 19) (s.indices 20)
        (s.indices 31) {published s with pc:=0} final ∧
      ticks ≤ NLALocalIterationCandidateProgram.clock q R n 1 1
        (s.indices 17) (s.indices 96081) (s.indices 31)+26 ∧
      final.indices 115021=s.indices 21 ∧
      NLAMatrixMemoryRefinement.readMatrix final.memory (final.indices 115021) n=D.B ∧
      (∀ x : ℕ,x<s.indices 31 → final.memory x=s.memory x) := by
  obtain ⟨hInput,hLambda,hQ,hF,hS,hz,hX,hW⟩:=layout_and_spans n s hn hSpans
  obtain ⟨hNodeRange,hQueryRange,hQueryAway⟩:=source_guards s D hWords hNodes hQueries hAway
  obtain ⟨heM,hhM⟩:=marshal_executes s hp
  let marshalled : MachineState:={published s with pc:=NLARootInitialCandidateMarshal.size}
  obtain ⟨tc,done,heC,hhC,hpcC,hC,hClockC⟩:=
    NLALocalIterationCandidateExecution.candidateProgram_correct scheme hq n 1 1
      (s.indices 15) (s.indices 17) (s.indices 16) (s.indices 17) (s.indices 96081)
      (s.indices 19) (s.indices 20) (s.indices 31) {published s with pc:=0} rfl hInput
      hLambda hQ hF hS hz hX hW hNodeRange hQueryRange hQueryAway
  let ticks:=24+1+(tc+1+0)
  have heM0 : execute marshalProgram 24 {s with pc:=0}=some marshalled := by
    have hReset : {s with pc:=0}=s := by rw [←hp]
    simpa only [hReset] using heM
  have hTrace : ChainExecution (sources scheme) s ticks done :=
    .cons _ _ s marshalled done 24 (tc+1+0) heM0 hhM
      (.cons _ [] marshalled done done tc 0 heC hhC (.nil done))
  have he:=NLARootChargedChainEndpoint.chain_executes (sources scheme) (size scheme)
    (by simp [sources]) s done ticks hp hTrace
  let final : MachineState:={done with pc:=size scheme}
  have hResult : NLALocalIterationCandidateData.Result scheme n 1 1 (s.indices 15) (s.indices 17)
      (s.indices 16) (s.indices 17) (s.indices 96081) (s.indices 19) (s.indices 20)
      (s.indices 31) {published s with pc:=0} final := result_output_pc hC (size scheme)
  have hCache : final.indices 115021=s.indices 21 :=
    (hResult.indices 115021 (by decide) (Or.inr (by decide))).trans
      ((cache_values s).2 115021 21 (by simp [cacheMap]))
  have hPrefix : ∀ x : ℕ,x<s.indices 31 → final.memory x=s.memory x := by
    intro x hx
    exact (hResult.memory_prefix x hx).trans (congrFun (published_memory s) x)
  have hBSpan : s.indices 21+2*(n*n) ≤ s.indices 31 := hSpans.2.2.2.2.2.1
  have hB : NLAMatrixMemoryRefinement.readMatrix final.memory (final.indices 115021) n=D.B := by
    rw [hCache]
    exact (NLASeedEigenvectorDirectMeaning.matrix_prefix n (s.indices 21) (s.indices 31)
      s.memory final.memory hBSpan hPrefix).trans hWords.1.symm
  refine ⟨ticks,final,he,program_halted scheme final rfl,rfl,hResult,?_,hCache,hB,hPrefix⟩
  dsimp only [ticks]
  omega

end NLARootInitialCandidateExecution
end
