module

public import SpectralRegularisation.Implementation.RootSeedBasisChainWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedBasisMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

theorem actual_stages (inverseProgram : Program) (q R : ℕ) (C : ℝ)
    (hSpec : NLAExternalUniformInverseBackend.StandaloneSpec inverseProgram q R 3 C)
    (s : MachineState) (hpc : s.pc=0) (hL : Layout s) (hDelta : 0 < s.registers 89) :
    ∃(ti tc tinv : ℕ) (i j l r : MachineState)
      (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))),
      StageRuns (sources inverseProgram) s
        (12+1+ti+1+7+1+tc+1+5+1+
          NLAOrdinaryRectangularProductProgram.clock 1 (s.indices 0)+1+3+1+tinv+1+11+1)
        (finalState inverseProgram s r) ∧
      ti ≤ 700*(s.indices 0+1)^3 ∧ tc ≤ 100*(s.indices 0+1)^3 ∧
      (tinv:ℝ) ≤ C*((max 1 (s.indices 0):ℕ):ℝ)^(3:ℕ) ∧ ChainData q R s i j l r pairs :=by
  let N:=s.indices 0
  let c:=run captureAssignments s
  obtain ⟨heC,hhC⟩:=capture_execute s hpc
  have hc : Cache s c:=capture_cache s
  obtain ⟨ti,i,pairs,heI,hhI,htI,hI⟩:=
    NLARootSeedInitializedMachine.initializedProgram_correct {c with pc:=0} rfl
      (capture_initialized_layout s hL)
  have hi : Cache s i:=(hc.pc_transfer 0).preserved
    (fun k hk => hI.indices k (by unfold cacheIndex at hk;omega))
  obtain ⟨heD,hhD⟩:=conjugation_setup_execute (hi.pc_transfer 0) rfl
  have hd : Cache s (conjugationState s {i with pc:=0}):=conjugation_cache (hi.pc_transfer 0)
  obtain ⟨tc,j,heJ,hhJ,htJ,hJ⟩:=
    NLARootSeedConjugationMachine.conjugationProgram_correct
      {conjugationState s {i with pc:=0} with pc:=0} rfl (conjugation_entry_layout s i hL)
  have hj : Cache s j:=(hd.pc_transfer 0).preserved
    (fun k hk => hJ.indices k (by unfold cacheIndex at hk;omega))
  let e:=run vectorAssignments {j with pc:=0}
  obtain ⟨heE,hhE⟩:=vector_setup_execute {j with pc:=0} rfl
  have he : Cache s e:=setters_cache (hj.pc_transfer 0) vectorAssignments (by simp)
  obtain ⟨hN,hOne,hV,hX,hY⟩:=vector_values (hj.pc_transfer 0)
  obtain ⟨l,heL,hhL,hwL,hmL,hfL⟩:=
    NLARootSeedKrylovMachine.product_kernel N (s.indices 18) (s.indices 21) (s.indices 22)
      (by simpa only [Nat.mul_assoc] using hL.matrix_before_y) hL.xy
      {e with pc:=0} rfl hN hOne hV hX hY
  have hl : Cache s l:=(he.pc_transfer 0).preserved
    (fun k hk => hfL.indices k (by unfold cacheIndex at hk;omega))
  have hVec : NLARootSeedKrylovMachine.SpanFrame j l (s.indices 22) N :=by
    intro addr haddr
    exact (hmL addr haddr).trans (congrFun (run_memory vectorAssignments {j with pc:=0}) addr)
  have hWords : ∀row < N, NLAPolynomialDegree.readComplex l.memory (s.indices 22) row=
      NLAOrdinaryRectangularProductWords.entryValue j.memory 1 N
        (s.indices 18) (s.indices 21) row 0 :=by
    intro row hrow
    simpa only [e,run_memory] using hwL row hrow
  have hVector:=last_vector_value hL hI hJ hWords
  let f:=run inverseAssignments {l with pc:=0}
  obtain ⟨heF,hhF⟩:=inverse_setup_execute {l with pc:=0} rfl
  have hf : Cache s f:=setters_cache (hl.pc_transfer 0) inverseAssignments (by simp)
  obtain ⟨hInvN,hSource,hOut⟩:=inverse_values (hl.pc_transfer 0)
  have hUnit : IsUnit (NLARootSeedKrylovWordBridge.matrixWords N (s.indices 20) f.memory) :=by
    have hq:=vector_preserves_unit hL hI hJ hVec hDelta
    simpa only [f,run_memory] using hq
  obtain ⟨tinv,r,heR,hhR,htR,hLeft,hRight,hLower,hOutside,hIndex,hReal⟩:=
    NLARootSeedInverseMachine.inverse_kernel inverseProgram q R C hSpec
      N (s.indices 20) (s.indices 24) {f with pc:=0} rfl hInvN hSource hOut
      (hL.matrix_before_c _ (by simp)) hUnit
  have hr : Cache s r:=(hf.pc_transfer 0).preserved
    (fun k hk => hIndex k (by unfold cacheIndex at hk;omega))
  obtain ⟨heOut,hhOut⟩:=restore_execute (hr.pc_transfer 0) rfl
  have hData : ChainData q R s i j l r pairs :=by
    constructor
    · exact hI
    · exact hJ
    · exact hVector
    · exact hVec
    · exact hLeft
    · exact hRight
    · intro addr haddr
      exact (hLower addr haddr).trans
        (congrFun (run_memory inverseAssignments {l with pc:=0}) addr)
    · intro addr haddr hscratch
      exact (hOutside addr haddr hscratch).trans
        (congrFun (run_memory inverseAssignments {l with pc:=0}) addr)
    · exact (hReal 88 (by decide)).trans
        ((congrFun (run_reals inverseAssignments {l with pc:=0}) 88).trans
          ((hfL.reals 88 (by decide)).trans
            ((congrFun (run_reals vectorAssignments {j with pc:=0}) 88).trans
              ((hJ.reals 88 (by decide)).trans
                (hI.eta.trans (congrArg (fun x : ℝ => x/128)
                  (congrFun (run_reals captureAssignments s) 89)))))))
    · exact hr
    · intro k hk
      exact (hIndex k (by omega)).trans
        ((setters_high inverseAssignments (by simp) _ k hk).trans
          ((hfL.indices k (by omega)).trans
            ((setters_high vectorAssignments (by simp) _ k hk).trans
              ((hJ.indices k (by omega)).trans
                ((conjugation_high s {i with pc:=0} k hk).trans
                  ((hI.indices k (by omega)).trans (capture_high s k hk)))))))
    · intro k hk
      exact (hReal k (by omega)).trans
        ((congrFun (run_reals inverseAssignments {l with pc:=0}) k).trans
          ((hfL.reals k (by omega)).trans
            ((congrFun (run_reals vectorAssignments {j with pc:=0}) k).trans
              ((hJ.reals k (by omega)).trans
                ((hI.reals k hk).trans (congrFun (run_reals captureAssignments s) k))))))
  have hNil : StageRuns [] {restoredState s {r with pc:=0} with pc:=0} 0
      {restoredState s {r with pc:=0} with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h9:=prepend_runs heOut hhOut hNil
  have h8:=prepend_runs heR hhR h9
  have h7:=prepend_runs heF hhF h8
  have h6:=prepend_runs heL hhL h7
  have h5:=prepend_runs heE hhE h6
  have h4:=prepend_runs heJ hhJ h5
  have h3:=prepend_runs heD hhD h4
  have h2:=prepend_runs heI hhI h3
  have h1:=prepend_runs heC hhC h2
  refine ⟨ti,tc,tinv,i,j,l,r,pairs,?_,htI,htJ,htR,hData⟩
  simpa only [sources,finalState,shiftedFinal,List.foldr_cons,List.foldr_nil,
    Nat.add_assoc,Nat.add_zero] using h1

end NLARootSeedBasisMachine
end
