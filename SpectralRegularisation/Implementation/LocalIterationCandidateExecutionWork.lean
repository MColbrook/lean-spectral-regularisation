module

public import SpectralRegularisation.Implementation.LocalIterationCandidateGeometryWork

@[expose] public section

/- Actual five-stage raw-array join. All intermediate cofactor, SH, selected
   vectors, caller inputs, trace and clock facts are constructed internally.
   Attributed program/compiler/control reuse receives zero repeated credit. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAUniformMatrixScheduler
open NLALocalIterationCandidateProgram NLALocalIterationCandidateData
open NLALocalIterationCandidateCache NLALocalIterationCandidateGeometry
open NLAFFTClientStoredCandidatePrefix
variable {q R : ℕ}

theorem candidateProgram_correct (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n r s lambda Q F S z X W B : ℕ) (state : MachineState) (hp : state.pc=0)
    (hInput : Inputs n r s lambda Q F S z X W B state)
    (hlambda : lambda+2*n ≤ B) (hQ : Q+2*n*r ≤ B) (hF : F+2*r*s ≤ B)
    (hS : S+2*n*s ≤ B) (hz : z+2*n ≤ B) (hX : X+2*n*n ≤ B) (hW : W+2*n*n ≤ B)
    (hNodes : Set.InjOn (readComplex state.memory lambda) (↑(Finset.range n)))
    (hQueries : Set.InjOn (readComplex state.memory z) (↑(Finset.range n)))
    (hAway : ∀i j : Fin n,readComplex state.memory z i.val≠readComplex state.memory lambda j.val) :
    ∃ticks final,execute (candidateProgram scheme) ticks state=some final ∧
      Halted (candidateProgram scheme) final ∧ final.pc=size scheme ∧
      Result scheme n r s lambda Q F S z X W B state final ∧
      ticks ≤ clock q R n r s S z B := by
  have hCInput:=cofactor_inputs n r s lambda Q F S z X W B state hInput
  have hCAway : ∀j,j<n → ∀ i : ℕ,i<n →
      readComplex (cofactorState state).memory z j≠readComplex (cofactorState state).memory lambda i := by
    intro j hj i hi
    simpa only [cofactor_memory] using hAway ⟨j,hj⟩ ⟨i,hi⟩
  obtain ⟨tc,cofactors,hC⟩:=NLAFFTClientResolventCofactorPairRoot.pairProgram_correct
    32 n r s lambda Q F S z n B (by decide) (cofactorState state) rfl hCInput
    hlambda hQ hF hS hz hCAway
  have hCachedC : Cache n r s lambda Q F S z X W B cofactors :=
    cache_transfer (cache_saved n r s lambda Q F S z X W B state hInput)
      (fun i hi=>hC.indices i (by omega))
  have hVInput:=vector_inputs n r s lambda Q F S z X W B cofactors hCachedC hC.returned
  have hPrefix : Prefix B state (vectorState cofactors) := by
    intro x hx
    exact (congrFun (vector_memory cofactors) x).trans
      ((hC.memory x (Or.inl hx)).trans (congrFun (cofactor_memory state) x))
  have hVQueries:=injective_prefix B z n state (vectorState cofactors) hPrefix hz hQueries
  have hVNodes:=injective_prefix B lambda n state (vectorState cofactors) hPrefix hlambda hNodes
  have hVAway:=apart_prefix B z lambda n state (vectorState cofactors) hPrefix hz hlambda hAway
  have hBase:=base_le_cofactorEnd n r s S B
  obtain ⟨hRightSource,hLeftSource⟩:=cofactor_payloads n r s S B
  have hAdjointSource:=adjoint_payload n r s S B
  obtain ⟨tv,vectors,hV⟩:=NLAFFTClientStoredCandidateRoot.candidateProgram_correct
    32 scheme (by decide) hq n r s lambda z Q
    (NLAFFTClientResolventCofactorPairGeometry.rightBase 32 n r s n S B)
    (NLAFFTClientResolventCofactorPairGeometry.leftBase 32 n r s n S B)
    B X W (cofactorEnd n r s S B) (vectorState cofactors) rfl hVInput
    (hlambda.trans hBase) (hz.trans hBase) (hQ.trans hBase) hRightSource hLeftSource
    hAdjointSource (hX.trans hBase) (hW.trans hBase) hVQueries hVNodes hVAway
  let saved:=run saveSetup {state with pc:=0}
  let ready:=run vectorSetup {cofactors with pc:=0}
  let done:=run publish {vectors with pc:=0}
  obtain ⟨heSave,hhSave,_⟩:=program_correct saveSetup {state with pc:=0} rfl
  obtain ⟨heReady,hhReady,_⟩:=program_correct vectorSetup {cofactors with pc:=0} rfl
  obtain ⟨hePublish,hhPublish,_⟩:=program_correct publish {vectors with pc:=0} rfl
  let ticks:=22+1+(tc+1+(16+1+(tv+1+(1+1+0))))
  have hTrace : ChainExecution (sources scheme) state ticks done :=
    .cons _ _ state saved done 22 _ heSave hhSave
      (.cons _ _ saved cofactors done tc _ hC.execution hC.halted
        (.cons _ _ cofactors ready done 16 _ heReady hhReady
          (.cons _ _ ready vectors done tv _ hV.execution hV.halted
            (.cons _ [] vectors done done 1 0 hePublish hhPublish (.nil done)))))
  let final : MachineState:={done with pc:=size scheme}
  have hExecution : execute (candidateProgram scheme) ticks state=some final :=
    chain_executes scheme state done ticks hp hTrace
  have hFinalIndex : ∀ i : ℕ,i≠31 → final.indices i=vectors.indices i := by
    intro i hi
    exact publish_index {vectors with pc:=0} i hi
  have hCachedV : Cache n r s lambda Q F S z X W B vectors :=
    cache_transfer (cache_vector hCachedC) (fun i hi=>hV.indices i (by omega))
  have hCachedFinal : Cache n r s lambda Q F S z X W B final :=
    cache_transfer hCachedV (fun i hi=>hFinalIndex i (by omega))
  have hFrontier : final.indices 31=compactFrontier n r s S B :=
    publish_frontier n r s lambda Q F S z X W B {vectors with pc:=0}
      (by exact {hCachedV with}) hV.returned.scratch_eq
  have hRight : final.indices 15=NLAFFTClientStoredCandidateGeometry.rightOutput
      n r s (cofactorEnd n r s S B) :=
    (hFinalIndex 15 (by decide)).trans hV.returned.right_eq
  have hLeft : final.indices 16=NLAFFTClientStoredCandidateGeometry.leftOutput
      n r s (cofactorEnd n r s S B) :=
    (hFinalIndex 16 (by decide)).trans hV.returned.left_eq
  obtain ⟨hRP,hLP,hAP,hEP⟩:=vector_pointers n r s lambda Q F S z X W B cofactors hCachedC hC.returned
  have hMemory : final.memory=vectors.memory := run_memory publish {vectors with pc:=0}
  obtain ⟨hRightLive,hLeftLive,hEndLive⟩:=persistent_live n r s S B
  have hCofactorPrefix : ∀ x : ℕ,x<cofactorEnd n r s S B → final.memory x=cofactors.memory x := by
    intro x hx
    exact (congrFun hMemory x).trans
      ((hV.memory x (hx.trans_le hEndLive) (Or.inl hx)).trans
        (congrFun (vector_memory cofactors) x))
  refine ⟨ticks,final,hExecution,program_halted scheme final rfl,rfl,?_,?_⟩
  · refine ⟨(hFinalIndex 0 (by decide)).trans hV.returned.n_eq,
      (hFinalIndex 1 (by decide)).trans hV.returned.r_eq,
      (hFinalIndex 2 (by decide)).trans hV.returned.s_eq,hRight,hLeft,hFrontier,
      (hFinalIndex 113711 (by decide)).trans ((hV.indices 113711 (by decide)).trans hRP),
      (hFinalIndex 113712 (by decide)).trans ((hV.indices 113712 (by decide)).trans hLP),
      (hFinalIndex 113713 (by decide)).trans ((hV.indices 113713 (by decide)).trans hAP),
      (hFinalIndex 113714 (by decide)).trans ((hV.indices 113714 (by decide)).trans hEP),
      hCachedFinal,?_,?_,?_,?_,?_,?_⟩
    · rw [hRight,hFrontier]
      exact hRightLive
    · rw [hLeft,hFrontier]
      exact hLeftLive
    · intro x hx
      exact (hCofactorPrefix x (hx.trans_le hBase)).trans
        ((hC.memory x (Or.inl hx)).trans (congrFun (cofactor_memory state) x))
    · intro i hi ho
      exact (hFinalIndex i (by omega)).trans ((hV.indices i hi).trans
        ((vector_indices {cofactors with pc:=0} i hi ho).trans
          ((hC.indices i (by omega)).trans (save_indices {state with pc:=0} i hi ho))))
    · intro i hi
      exact (congrFun (run_reals publish {vectors with pc:=0}) i).trans
        ((hV.reals i hi).trans ((congrFun (run_reals vectorSetup {cofactors with pc:=0}) i).trans
          ((hC.reals i hi).trans (congrFun (run_reals saveSetup {state with pc:=0}) i))))
    · exact ⟨tc,cofactors,hC,tv,vectors,hV,hMemory,hCofactorPrefix⟩
  · have hc:=hC.clock
    have hv:=hV.clock
    dsimp only [clock,ticks]
    omega

end NLALocalIterationCandidateExecution
