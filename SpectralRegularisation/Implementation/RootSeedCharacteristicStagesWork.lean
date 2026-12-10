module

public import SpectralRegularisation.Implementation.RootSeedCharacteristicChainWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCharacteristicMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

theorem actual_stages (inverseProgram : Program) (q R : ℕ) (C : ℝ)
    (hSpec : NLAExternalUniformInverseBackend.StandaloneSpec inverseProgram q R 3 C)
    (hC : 0 < C) (s : MachineState) (hpc : s.pc=0)
    (hL : NLARootSeedBasisMachine.Layout s) (hDelta : 0 < s.registers 89) :
    ∃(tb : ℕ) (b v m : MachineState)
      (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))),
      StageRuns (sources inverseProgram) s
        (18+1+tb+1+5+1+NLAOrdinaryRectangularProductProgram.clock 1 (s.indices 0)+1+
          3+1+(13*s.indices 0+13)+1+13+1) (finalState inverseProgram s m) ∧
      (tb:ℝ) ≤ (C+900)*((s.indices 0+1:ℕ):ℝ)^(3:ℕ) ∧ ChainData q R s b v m pairs :=by
  let N:=s.indices 0
  let c:=run captureAssignments s
  obtain ⟨heC,hhC⟩:=capture_execute s hpc
  have hc : Cache s c:=capture_cache s
  have hDelta' : 0 < ({c with pc:=0}:MachineState).registers 89 :=by
    change 0 < (run captureAssignments s).registers 89
    rw [run_reals]
    exact hDelta
  obtain ⟨tb,b,pairs,heB,hhB,htB,hB,hDistance⟩:=
    NLARootSeedBasisMachine.basisProgram_correct inverseProgram q R C hSpec hC
      {c with pc:=0} rfl (capture_layout s hL) hDelta'
  have hb : Cache s b:=(hc.pc_transfer 0).preserved
    (fun k hk => hB.indices k (by unfold cacheIndex at hk;omega))
  let a:=run productAssignments {b with pc:=0}
  obtain ⟨heA,hhA⟩:=product_setup_execute {b with pc:=0} rfl
  have ha : Cache s a:=setters_cache (hb.pc_transfer 0) productAssignments (by simp)
  obtain ⟨hN,hOne,hInv,hLast,hE⟩:=product_values (hb.pc_transfer 0)
  obtain ⟨v,heV,hhV,hwV,hmV,hfV⟩:=
    NLARootSeedKrylovMachine.product_kernel N (s.indices 24) (s.indices 22) (coefficientBase s)
      (coefficient_separation s) (last_vector_separation s hL)
      {a with pc:=0} rfl hN hOne hInv hLast hE
  have hv : Cache s v:=(ha.pc_transfer 0).preserved
    (fun k hk => hfV.indices k (by unfold cacheIndex at hk;omega))
  have hVec : NLARootSeedKrylovMachine.SpanFrame b v (coefficientBase s) N :=by
    intro addr haddr
    exact (hmV addr haddr).trans (congrFun (run_memory productAssignments {b with pc:=0}) addr)
  have hWords : ∀row < N, NLAPolynomialDegree.readComplex v.memory (coefficientBase s) row=
      NLAOrdinaryRectangularProductWords.entryValue b.memory 1 N (s.indices 24) (s.indices 22) row 0 :=by
    intro row hrow
    simpa only [a,run_memory] using hwV row hrow
  have hCoefficient : NLARootSeedBasisMachine.vectorWords N (coefficientBase s) v.memory=
      (NLARootSeedKrylovWordBridge.matrixWords N (s.indices 24) b.memory).mulVec
        (NLARootSeedBasisMachine.vectorWords N (s.indices 22) b.memory) :=by
    funext row
    exact (hWords row.val row.isLt).trans
      (NLARootSeedBasisMachine.entryValue_mulVec N (s.indices 24) (s.indices 22) b.memory row)
  obtain ⟨heD,hhD⟩:=monic_setup_correct (hv.pc_transfer 0) rfl
  have hd : Cache s (monicState s {v with pc:=0}):=monic_cache (hv.pc_transfer 0)
  obtain ⟨m,heM,hhM,hM⟩:=NLARootSeedMonicTableMachine.monicProgram_correct
    {monicState s {v with pc:=0} with pc:=0} rfl
    (by simp [monicState,Function.update_apply,tableBase])
  have hMonicCount : (monicState s {v with pc:=0}).indices 0=s.indices 0 :=by
    simp [monicState,Function.update_apply]
  have heMExact : execute NLARootSeedMonicTableMachine.monicProgram (13*s.indices 0+13)
      {monicState s {v with pc:=0} with pc:=0}=some m :=by
    simpa only [hMonicCount] using heM
  have hm : Cache s m:=(hd.pc_transfer 0).preserved
    (fun k hk => hM.indices k (by unfold cacheIndex at hk;omega))
  obtain ⟨heOut,hhOut⟩:=restore_execute (hm.pc_transfer 0) rfl
  have hData : ChainData q R s b v m pairs :=by
    constructor
    · exact hB
    · exact hCoefficient
    · exact hVec
    · exact hM.words
    · exact hM.outside
    · exact hm
    · intro k hk
      exact (hM.indices k (by omega)).trans
        ((monic_high s {v with pc:=0} k hk).trans
          ((hfV.indices k (by omega)).trans
            (setters_high productAssignments (by simp) {b with pc:=0} k hk)))
    · intro k hk
      exact (hM.reals k (by omega)).trans
        ((hfV.reals k (by omega)).trans
          (congrFun (run_reals productAssignments {b with pc:=0}) k))
  have hNil : StageRuns [] {restoredState s {m with pc:=0} with pc:=0} 0
      {restoredState s {m with pc:=0} with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h7:=prepend_runs heOut hhOut hNil
  have h6:=prepend_runs heMExact hhM h7
  have h5:=prepend_runs heD hhD h6
  have h4:=prepend_runs heV hhV h5
  have h3:=prepend_runs heA hhA h4
  have h2:=prepend_runs heB hhB h3
  have h1:=prepend_runs heC hhC h2
  refine ⟨tb,b,v,m,pairs,?_,htB,hData⟩
  simpa only [sources,finalState,shiftedFinal,List.foldr_cons,List.foldr_nil,
    N,Nat.add_assoc,Nat.add_zero] using h1

end NLARootSeedCharacteristicMachine
end
