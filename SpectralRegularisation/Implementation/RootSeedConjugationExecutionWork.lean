module

public import SpectralRegularisation.Implementation.RootSeedConjugationOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedConjugationMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

theorem conjugation_runs (s : MachineState) (hpc : s.pc=0) (hL : Layout s) :
    ∃f, StageRuns sources s
      (8+1+5+1+NLAOrdinaryRectangularProductProgram.clock (s.indices 0) (s.indices 0)+1+
        5+1+NLAOrdinaryRectangularProductProgram.clock (s.indices 0) (s.indices 0)+1+
        5+1+NLAOrdinaryRectangularProductProgram.clock (s.indices 0) (s.indices 0)+1+7+1) f ∧
      Output s f :=by
  let N:=s.indices 0
  let c:=run captureAssignments s
  obtain ⟨heC,hhC⟩:=capture_execute s hpc
  have hc : Cache s c:=capture_cache s
  let a:=run firstAssignments {c with pc:=0}
  have heA : execute firstSetupProgram 5 {c with pc:=0}=some a ∧ Halted firstSetupProgram a :=by
    have h:=program_correct firstAssignments {c with pc:=0} rfl
    exact ⟨h.1,h.2.1⟩
  have ha : Cache s a:=setters_cache (hc.pc_transfer 0) firstAssignments (by simp)
  obtain ⟨hN,hCols,hK,hL',hB⟩:=first_values (hc.pc_transfer 0)
  obtain ⟨x,heX,hhX,hwX,hmX,hfX⟩:=
    square_product_kernel N (s.indices 17) (s.indices 15) (s.indices 19)
      (by simpa only [Nat.mul_assoc] using hL.source_end (s.indices 17) (by simp))
      (by simpa only [Nat.mul_assoc] using hL.source_end (s.indices 15) (by simp))
      {a with pc:=0} rfl hN hCols hK hL' hB
  have hx : Cache s x:=(ha.pc_transfer 0).kernel hfX
  let d:=run secondAssignments {x with pc:=0}
  have heD : execute secondSetupProgram 5 {x with pc:=0}=some d ∧ Halted secondSetupProgram d :=by
    have h:=program_correct secondAssignments {x with pc:=0} rfl
    exact ⟨h.1,h.2.1⟩
  have hd : Cache s d:=setters_cache (hx.pc_transfer 0) secondAssignments (by simp)
  obtain ⟨hN2,hCols2,hK2,hL2,hB2⟩:=second_values (hx.pc_transfer 0)
  have hUB : s.indices 16+2*(N*N) ≤ s.indices 20 :=by
    have hu:=hL.source_end (s.indices 16) (by simp)
    have hw:=hL.wb
    dsimp [N]
    omega
  obtain ⟨y,heY,hhY,hwY,hmY,hfY⟩:=
    square_product_kernel N (s.indices 19) (s.indices 16) (s.indices 20)
      (by simpa only [Nat.mul_assoc] using hL.wb)
      (by simpa only [Nat.mul_assoc] using hUB)
      {d with pc:=0} rfl hN2 hCols2 hK2 hL2 hB2
  have hy : Cache s y:=(hd.pc_transfer 0).kernel hfY
  let e:=run thirdAssignments {y with pc:=0}
  have heE : execute thirdSetupProgram 5 {y with pc:=0}=some e ∧ Halted thirdSetupProgram e :=by
    have h:=program_correct thirdAssignments {y with pc:=0} rfl
    exact ⟨h.1,h.2.1⟩
  have he : Cache s e:=setters_cache (hy.pc_transfer 0) thirdAssignments (by simp)
  obtain ⟨hN3,hCols3,hK3,hL3,hB3⟩:=third_values (hy.pc_transfer 0)
  obtain ⟨z,heZ,hhZ,hwZ,hmZ,hfZ⟩:=
    square_product_kernel N (s.indices 17) (s.indices 18) (s.indices 19)
      (by simpa only [Nat.mul_assoc] using hL.source_end (s.indices 17) (by simp))
      (by simpa only [Nat.mul_assoc] using hL.kw)
      {e with pc:=0} rfl hN3 hCols3 hK3 hL3 hB3
  have hz : Cache s z:=(he.pc_transfer 0).kernel hfZ
  obtain ⟨heF,hhF⟩:=restore_execute (hz.pc_transfer 0) rfl
  have haMem : a.memory=s.memory:=
    (run_memory firstAssignments {c with pc:=0}).trans (run_memory captureAssignments s)
  have hdMem : d.memory=x.memory:=run_memory secondAssignments {x with pc:=0}
  have heMem : e.memory=y.memory:=run_memory thirdAssignments {y with pc:=0}
  have hSX : NLARootSeedKrylovMachine.SpanFrame s x (s.indices 19) (N*N) :=by
    intro addr haddr
    exact (hmX addr haddr).trans (congrFun haMem addr)
  have hXY : NLARootSeedKrylovMachine.SpanFrame x y (s.indices 20) (N*N) :=by
    intro addr haddr
    exact (hmY addr haddr).trans (congrFun hdMem addr)
  have hYZ : NLARootSeedKrylovMachine.SpanFrame y z (s.indices 19) (N*N) :=by
    intro addr haddr
    exact (hmZ addr haddr).trans (congrFun heMem addr)
  have hXValues : NLARootSeedKrylovWordBridge.matrixWords N (s.indices 19) x.memory=
      NLARootSeedKrylovWordBridge.matrixWords N (s.indices 17) s.memory*
        NLARootSeedKrylovWordBridge.matrixWords N (s.indices 15) s.memory :=by
    simpa only [haMem] using hwX
  have hYValues : NLARootSeedKrylovWordBridge.matrixWords N (s.indices 20) y.memory=
      NLARootSeedKrylovWordBridge.matrixWords N (s.indices 19) x.memory*
        NLARootSeedKrylovWordBridge.matrixWords N (s.indices 16) x.memory :=by
    simpa only [hdMem] using hwY
  have hZValues : NLARootSeedKrylovWordBridge.matrixWords N (s.indices 19) z.memory=
      NLARootSeedKrylovWordBridge.matrixWords N (s.indices 17) y.memory*
        NLARootSeedKrylovWordBridge.matrixWords N (s.indices 18) y.memory :=by
    simpa only [heMem] using hwZ
  obtain ⟨hPerturbation,hBasis⟩:=triple_values hL hSX hXY hYZ hXValues hYValues hZValues
  have hNil : StageRuns [] {restoredState s {z with pc:=0} with pc:=0} 0
      {restoredState s {z with pc:=0} with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h8:=prepend_runs heF hhF hNil
  have h7:=prepend_runs heZ hhZ h8
  have h6:=prepend_runs heE.1 heE.2 h7
  have h5:=prepend_runs heY hhY h6
  have h4:=prepend_runs heD.1 heD.2 h5
  have h3:=prepend_runs heX hhX h4
  have h2:=prepend_runs heA.1 heA.2 h3
  have h1:=prepend_runs heC hhC h2
  obtain ⟨hfMem,hfReal,h0,h15,h16,h17,h18,h19,h20⟩:=final_fields s z
  refine ⟨finalState s z,?_,?_⟩
  · simpa only [sources,finalState,shiftedFinal,List.foldr_cons,List.foldr_nil,
      Nat.add_assoc,Nat.add_zero] using h1
  constructor
  · exact h0
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · rw [hfMem]
    exact source_matrix_three _ _ _ _ s x y z (hL.source_end (s.indices 15) (by simp)) hL.wb hSX hXY hYZ
  · rw [hfMem]
    exact source_matrix_three _ _ _ _ s x y z (hL.source_end (s.indices 16) (by simp)) hL.wb hSX hXY hYZ
  · rw [hfMem]
    exact source_matrix_three _ _ _ _ s x y z (hL.source_end (s.indices 17) (by simp)) hL.wb hSX hXY hYZ
  · rw [hfMem]
    exact source_matrix_three _ _ _ _ s x y z hL.kw hL.wb hSX hXY hYZ
  · rw [hfMem];exact hPerturbation
  · rw [hfMem];exact hBasis
  · intro addr hW hB
    exact (congrFun hfMem addr).trans (triple_outside hSX hXY hYZ addr hW hB)
  · intro i hi
    exact (final_high s z i hi).trans
      ((hfZ.indices i (by omega)).trans
        ((setters_high thirdAssignments (by simp) _ i hi).trans
          ((hfY.indices i (by omega)).trans
            ((setters_high secondAssignments (by simp) _ i hi).trans
              ((hfX.indices i (by omega)).trans
                ((setters_high firstAssignments (by simp) _ i hi).trans (capture_high s i hi)))))))
  · intro r hr
    exact (congrFun hfReal r).trans
      ((hfZ.reals r hr).trans ((congrFun (run_reals thirdAssignments {y with pc:=0}) r).trans
        ((hfY.reals r hr).trans ((congrFun (run_reals secondAssignments {x with pc:=0}) r).trans
          ((hfX.reals r hr).trans ((congrFun (run_reals firstAssignments {c with pc:=0}) r).trans
            (congrFun (run_reals captureAssignments s) r)))))))

theorem conjugationProgram_correct (s : MachineState) (hpc : s.pc=0) (hL : Layout s) :
    ∃t f, execute conjugationProgram t s=some f ∧ Halted conjugationProgram f ∧
      t ≤ 100*(s.indices 0+1)^3 ∧ Output s f :=by
  obtain ⟨f,hr,ho⟩:=conjugation_runs s hpc hL
  exact ⟨_,f,stages_execute hr,stages_halted hr,conjugation_clock_bound _,ho⟩

end NLARootSeedConjugationMachine
end
