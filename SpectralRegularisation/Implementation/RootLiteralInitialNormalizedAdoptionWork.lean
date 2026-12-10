module

public import SpectralRegularisation.Implementation.RootLiteralInitialNormalizedAdoptionDataWork

@[expose] public section

/-! One fixed literal-input program through stronger root approximation,
actual cofactor/candidate production and actual column normalization.
Every earlier history/domain/error/precision/clock conclusion is retained.
The returned physical candidate basis and factors are computed, with no
source or normalization witness supplied as an input. Basis inversion,
accuracy correction, iterative adoption and Main remain separate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralInitialNormalizedAdoption
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootInitialCandidateMarshal NLAResolventTrueVectors NLAResolventVectorAccuracy
  NLASourceDiagonalisationAccuracy NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

def sources (rawProgram : Program) : List Program :=
  [rawProgram,NLARootCandidateNormalizationCaller.program]

def size (rawProgram : Program) : ℕ := ((sources rawProgram).map List.length).sum

def program (rawProgram : Program) : Program :=
  chainCode (sources rawProgram) 0 (size rawProgram)++[.halt]

theorem program_halted (rawProgram : Program) (s : MachineState) (hp : s.pc=size rawProgram) :
    Halted (program rawProgram) s := by
  have h:=instruction_at_prefix (chainCode (sources rawProgram) 0 (size rawProgram)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,program,hp,size] using h

theorem exists_verified_literal_initial_normalized_adoption_candidates {q R : ℕ}
    (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q) :
    ∃ (rawCode code : Program) (K : ℝ),0<K ∧
      ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),
        2 ≤ n → 0<delta → delta<1/2 → ‖A‖ ≤ 1 →
        ∃ (a b c t : ℕ) (reference roots raw final : MachineState)
          (D : SourceData n 1 1) (p : Parameters) (C : Choices D (queries n raw)),
          execute rawCode ((a+1+(b+1+0))+1+(c+1+0)) (initialState n A delta)=some raw ∧
          Halted rawCode raw ∧ InitialData scheme K n A delta a b c reference roots raw D p ∧
          execute code (((a+1+(b+1+0))+1+(c+1+0))+1+(t+1+0))
            (initialState n A delta)=some final ∧ Halted code final ∧
          t ≤ 1200*(n+1)^2 ∧
          NLARootCandidateNormalizationBoundary.Result n raw final D (queries n raw) C ∧
          queries n final=queries n raw := by
  obtain ⟨rawCode,K,hK,hRaw⟩:=
    NLARootLiteralInitialAdoptionCandidateGuards.exists_verified_literal_initial_adoption_candidates_with_guards scheme hq
  refine ⟨rawCode,program rawCode,K,hK,?_⟩
  intro n A delta hn hd hHalf hA
  obtain ⟨a,b,c,reference,roots,raw,D,p,heRaw,hhRaw,hHistory,hWords,hSpans,hParameters,
    hLargest,hOriginalH,hNorm,hStrong,hBits,hCandidates,hB,hCache,hAccuracy,hAway,
    hError,hDiscr,hInitClock,hRootClock,hCandidateClock,hRight,hLeft,hPair,hPositive⟩:=
      hRaw n A delta hn hd hHalf hA
  have hData : InitialData scheme K n A delta a b c reference roots raw D p :=
    ⟨hHistory,hWords,hSpans,hParameters,hLargest,hOriginalH,hNorm,hStrong,hBits,
      hCandidates,hB,hCache,hAccuracy,hAway,hError,hDiscr,hInitClock,hRootClock,
      hCandidateClock,hRight,hLeft,hPair,hPositive⟩
  have hPhysical : ∀ i j : Fin n,
      NLAMatrixMemoryRefinement.readMatrix raw.memory (raw.indices 15) n i j=
        sourceRight D (queries n raw j) 0 i 0 := by
    intro i j
    simpa only [NLAMatrixMemoryRefinement.readMatrix,NLAMatrixBlockGather.complexWord,NLAPolynomialDegree.readComplex,queries,Nat.mul_comm] using hRight i j
  obtain ⟨t,done,C,heN,hhN,hpcN,ht,hNormalized⟩:=
    NLARootCandidateNormalizationBoundary.program_correct n {raw with pc:=0} rfl
      hCandidates.dimension hCandidates.right_live hCandidates.left_live D (queries n raw)
        hPhysical hAccuracy
  have hN : NLARootCandidateNormalizationBoundary.Result n raw done D (queries n raw) C :=
    normalization_input_pc_forget 0 hNormalized
  let rawTicks:=(a+1+(b+1+0))+1+(c+1+0)
  let ticks:=rawTicks+1+(t+1+0)
  have hTrace : ChainExecution (sources rawCode) (initialState n A delta) ticks done :=
    .cons _ _ (initialState n A delta) raw done rawTicks (t+1+0) heRaw hhRaw
      (.cons _ [] raw done done t 0 heN hhN (.nil done))
  have he:=NLARootChargedChainEndpoint.chain_executes (sources rawCode) (size rawCode)
    (by simp [sources]) (initialState n A delta) done ticks rfl hTrace
  let final : MachineState:={done with pc:=size rawCode}
  have hFinal:=normalization_output_pc hN (size rawCode)
  have hQueryPointer : final.indices 115022=raw.indices 115022 :=
    hFinal.indices 115022 (by decide) (Or.inr (by decide)) (Or.inl (by decide))
      (by decide) (by decide) (by decide) (by decide)
  have hQueries : queries n final=queries n raw := by
    funext i
    unfold queries
    rw [hQueryPointer]
    exact NLARootLiteralInitialAdoptionCandidates.query_words_prefix raw.memory final.memory
      (raw.indices 115022) (raw.indices 31) hData.query_live
        (fun x hx=>hFinal.memory x (Or.inl hx)) i
  exact ⟨a,b,c,t,reference,roots,raw,final,D,p,C,heRaw,hhRaw,hData,he,
    program_halted rawCode final rfl,ht,hFinal,hQueries⟩

end NLARootLiteralInitialNormalizedAdoption
end
