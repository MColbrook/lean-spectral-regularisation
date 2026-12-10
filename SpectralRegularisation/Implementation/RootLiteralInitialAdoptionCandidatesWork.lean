module

public import SpectralRegularisation.Implementation.RootInitialCandidateExecutionWork
public import SpectralRegularisation.Implementation.RootLiteralInitialAdoptionRootsWork

@[expose] public section

/-! Stronger-precision literal-input batch-reference auxiliary through actual root,
cofactor and full-vector production. The original current-eigensystem
selection policy, basis adoption and fast inner norm estimator remain
separate. Initialization has its uniform cubic log12 bound; root and
candidate costs retain their exact, honest existing budgets. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralInitialAdoptionCandidates
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootInitialCandidateMarshal NLARootLiteralInitialRoots
  NLARootLiteralInitialReference NLARootInitialReferenceController NLAResolventTrueVectors
  NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

def sources {q R : ℕ} (initialProgram : Program) (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [initialProgram,NLARootInitialCandidateExecution.candidateProgram scheme]

def size {q R : ℕ} (initialProgram : Program) (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ :=
  ((sources initialProgram scheme).map List.length).sum

def program {q R : ℕ} (initialProgram : Program) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources initialProgram scheme) 0 (size initialProgram scheme)++[.halt]

theorem program_halted {q R : ℕ} (initialProgram : Program) (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hp : s.pc=size initialProgram scheme) : Halted (program initialProgram scheme) s := by
  have h:=instruction_at_prefix (chainCode (sources initialProgram scheme) 0 (size initialProgram scheme)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,program,hp,size] using h

theorem query_words_prefix {n : ℕ} (old new : ℕ→ℝ) (base frontier : ℕ)
    (hSpan : base+2*n  ≤  frontier) (hPrefix : ∀ x : ℕ,x<frontier → new x=old x) (i : Fin n) :
    NLAPolynomialDegree.readComplex new base i.val=NLAPolynomialDegree.readComplex old base i.val := by
  apply Complex.ext
  · exact hPrefix _ (by have:=i.isLt;omega)
  · exact hPrefix _ (by have:=i.isLt;omega)

theorem exists_verified_literal_initial_adoption_candidates {q R : ℕ}
    (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2  ≤  q) :
    ∃ (code : Program) (K : ℝ),0<K ∧
      ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),
        2  ≤  n → 0<delta → delta<1/2 → ‖A‖  ≤  1 →
        ∃ (a b c : ℕ) (reference roots final : MachineState) (D : SourceData n 1 1) (p : Parameters),
          execute code ((a+1+(b+1+0))+1+(c+1+0)) (initialState n A delta)=some final ∧ Halted code final ∧
          InitialHistory n q R A delta reference ∧ SourceWords n roots D ∧ Spans n roots ∧
          NLARootInitialParameters.Words n delta roots p ∧ NLARootInitialParameters.Largest p ∧ D.H=H p ∧
          (∀ i : Fin n,‖D.μ i‖ ≤ 2) ∧
          (∀ i : Fin n,‖NLAPolynomialDegree.readComplex final.memory (final.indices 115022) i.val-D.μ i‖
             ≤ eta p*(D.H⁻¹)^(100*n)) ∧
          roots.indices 4500=2*NLALocalIterationRootPrecisionProgram.requestedBits p.n p.L ∧
          NLALocalIterationCandidateData.Result scheme n 1 1 (roots.indices 15) (roots.indices 17)
            (roots.indices 16) (roots.indices 17) (roots.indices 96081) (roots.indices 19) (roots.indices 20)
            (roots.indices 31) {published roots with pc:=0} final ∧
          NLAMatrixMemoryRefinement.readMatrix final.memory (final.indices 115021) n=D.B ∧
          (∀ d i,(d,i) ∈ cacheMap → final.indices d=roots.indices i) ∧
          (∀ i : Fin n,‖NLAPolynomialDegree.readComplex final.memory (final.indices 115022) i.val-D.μ i‖
             ≤  D.H⁻¹^(60*n)) ∧
          (∀ i j : Fin n,NLAPolynomialDegree.readComplex final.memory (final.indices 115022) i.val
             ≠  D.eigenvals j) ∧
          ‖D.B-A‖ < delta/3 ∧
          8*NLARootOldPoleReferenceDistance.paperG0 n delta  ≤  ‖D.B.charpoly.discr‖ ∧
          (a:ℝ)  ≤  K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 ∧
          (b:ℝ)  ≤  NLARootAdoptionRoot.timeBudget {reference with pc:=0} ∧
          c  ≤  NLALocalIterationCandidateProgram.clock q R n 1 1
            (roots.indices 17) (roots.indices 96081) (roots.indices 31)+26 := by
  obtain ⟨initialProgram,K,hK,hInitial⟩:=NLARootLiteralInitialAdoptionRoots.exists_verified_literal_initial_adoption_roots scheme hq
  refine ⟨program initialProgram scheme,K,hK,?_⟩
  intro n A delta hn hd hHalf hA
  obtain ⟨a,b,reference,roots,D,p,heI,hhI,hHistory,hWords,hParameters,hLargest,hOriginalH,
    hN,hWidth,hDelta,hDepth,hM,hBatchK,hSpans,hNodes,hNorm,hStrong,hAccuracy,hQueries,hAway,
    hBits,hError,hDiscr,hClockI,hClockR,hTotal⟩:=
    hInitial n A delta hn hd hHalf hA
  obtain ⟨c,done,heC,hhC,hpcC,hC,hClockC,hCachedB,hB,hPrefix⟩:=
    NLARootInitialCandidateExecution.produces_candidates scheme hq {roots with pc:=0} rfl hN
      (spans_pc_transfer hSpans 0) D (words_pc_transfer hWords 0) hNodes hQueries hAway
  let ticks:=(a+1+(b+1+0))+1+(c+1+0)
  have hTrace : ChainExecution (sources initialProgram scheme) (initialState n A delta) ticks done :=
    .cons _ _ (initialState n A delta) roots done (a+1+(b+1+0)) (c+1+0) heI hhI
      (.cons _ [] roots done done c 0 heC hhC (.nil done))
  have he:=NLARootChargedChainEndpoint.chain_executes (sources initialProgram scheme)
    (size initialProgram scheme) (by simp [sources]) (initialState n A delta) done ticks rfl hTrace
  let final : MachineState:={done with pc:=size initialProgram scheme}
  have hFinal : NLALocalIterationCandidateData.Result scheme n 1 1 (roots.indices 15) (roots.indices 17)
      (roots.indices 16) (roots.indices 17) (roots.indices 96081) (roots.indices 19) (roots.indices 20)
      (roots.indices 31) {published roots with pc:=0} final :=
    NLARootInitialCandidateExecution.result_output_pc hC (size initialProgram scheme)
  have hCache : ∀ d i,(d,i) ∈ cacheMap → final.indices d=roots.indices i := by
    intro d i hi
    have hHigh : 115000  ≤  d := by
      simp only [cacheMap,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hi
      omega
    exact (hFinal.indices d (by omega) (Or.inr (by omega))).trans ((cache_values roots).2 d i hi)
  have hQuery (i : Fin n) : NLAPolynomialDegree.readComplex final.memory (final.indices 115022) i.val=
      NLAPolynomialDegree.readComplex roots.memory (roots.indices 96081) i.val := by
    rw [hCache 115022 96081 (by simp [cacheMap])]
    exact query_words_prefix roots.memory final.memory (roots.indices 96081) (roots.indices 31)
      (le_of_eq hSpans.2.2.2.2.2.2) hPrefix i
  refine ⟨a,b,c,reference,roots,final,D,p,he,program_halted initialProgram scheme final rfl,
    hHistory,hWords,hSpans,hParameters,hLargest,hOriginalH,hNorm,?_,hBits,hFinal,hB,hCache,
    ?_,?_,hError,hDiscr,hClockI,hClockR,hClockC⟩
  · intro i
    rw [hQuery]
    exact hStrong i
  · intro i
    rw [hQuery]
    exact hAccuracy i
  · intro i j
    rw [hQuery]
    exact hAway i j

end NLARootLiteralInitialAdoptionCandidates
end
