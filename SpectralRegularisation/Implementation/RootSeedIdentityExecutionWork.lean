module

public import SpectralRegularisation.Implementation.RootSeedIdentityOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedIdentityMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

theorem identity_runs (s : MachineState) (hpc : s.pc=0) :
    ∃t f, StageRuns sources s t f ∧ t ≤ 6*s.indices 0*s.indices 0+4*s.indices 0+32 ∧ Output s f :=by
  let N:=s.indices 0
  let base:=s.indices 16
  let c:=run captureAssignments s
  obtain ⟨heC,hhC⟩:=capture_execute s hpc
  have hc : Cache s c:=capture_cache s
  let a:=fillSetupState {c with pc:=0}
  obtain ⟨heA,hhA⟩:=fillSetup_execute {c with pc:=0} rfl
  have ha : Cache s a:=fillSetup_cache (hc.pc_transfer 0)
  obtain ⟨h0A,h16A,hValue⟩:=fillSetup_values (hc.pc_transfer 0)
  obtain ⟨z,heZ,hhZ,hpcZ,hwZ,hmZ,hiZ,hrZ,h0Z,h16Z,h1Z,h3Z⟩:=
    NLAComplexConstantFill.fillProgram_correct (N*N) base 0 {a with pc:=0} rfl h0A h16A hValue
  have hz : Cache s z:=ha.preserved (fun i hi => hiZ i (by unfold cacheIndex at hi;omega))
  let d:=run diagonalAssignments {z with pc:=0}
  obtain ⟨heD,hhD⟩:=diagonal_setup_execute {z with pc:=0} rfl
  obtain ⟨h0D,h1D,h17D⟩:=diagonal_values (hz.pc_transfer 0)
  have hd : Cache s d:=setters_cache (hz.pc_transfer 0) diagonalAssignments (by simp)
  obtain ⟨td,w,heW,hhW,hpcW,htW,hwW,hmW,hiW,hrW⟩:=
    NLAIdentityPaddingDiagonal.diagonalProgram_correct N 0 base (by omega) {d with pc:=0} rfl h0D h1D h17D
  have hw : Cache s w:=hd.preserved (fun i hi => hiW i (by unfold cacheIndex at hi;omega))
  let out:=run restoreAssignments {w with pc:=0}
  obtain ⟨heOut,hhOut⟩:=restore_execute {w with pc:=0} rfl
  obtain ⟨h0Out,h16Out⟩:=restore_values (hw.pc_transfer 0)
  have hNil : StageRuns [] {out with pc:=0} 0 {out with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h6:=prepend_runs heOut hhOut hNil
  have h5:=prepend_runs heW hhW h6
  have h4:=prepend_runs heD hhD h5
  have h3:=prepend_runs heZ hhZ h4
  have h2:=prepend_runs heA hhA h3
  have h1:=prepend_runs heC hhC h2
  let ticks:=3+1+4+1+(6*(N*N)+4)+1+3+1+td+1+2+1
  let f:=shiftedFinal sources {out with pc:=0}
  have hRuns : StageRuns sources s ticks f:=by
    simpa only [sources,ticks,f,shiftedFinal,List.foldr_cons,List.foldr_nil,Nat.add_assoc,Nat.add_zero] using h1
  have hEnd:=shiftedFinal_fields sources {out with pc:=0}
  have hMem : f.memory=w.memory:=hEnd.1.trans (run_memory restoreAssignments {w with pc:=0})
  have hMatrix : NLARootSeedKrylovWordBridge.matrixWords N base w.memory=1:=by
    apply diagonal_identity N base z.memory w.memory hwZ
    · intro i hi
      exact hwW i (by omega) hi
    · intro addr haddr
      simpa only [d,run_memory] using hmW addr (fun i _ hi => haddr i hi)
  refine ⟨ticks,f,hRuns,identity_clock_bound N td (by simpa using htW),?_⟩
  constructor
  · exact (congrFun hEnd.2.2 0).trans h0Out
  · exact (congrFun hEnd.2.2 16).trans h16Out
  · rw [hMem]
    exact hMatrix
  · intro addr ha'
    have hAvoid : ∀i, 0 ≤ i → i < N → addr ≠ NLAIdentityPaddingDiagonal.diagonalAddress base N i :=by
      intro i hzero hi heq
      have hFlat:=NLARootSeedKrylovMachine.flat_index_lt N i i hi hi
      rw [diagonalAddress_eq] at heq
      dsimp [N,base] at hFlat heq
      omega
    exact (congrFun hMem addr).trans ((hmW addr hAvoid).trans (by
      simpa only [d,run_memory,a,fillSetupState,c] using hmZ addr ha'))
  · intro i hi
    exact (congrFun hEnd.2.2 i).trans ((setters_high restoreAssignments (by simp) _ i (by omega)).trans
      ((hiW i (by omega)).trans ((setters_high diagonalAssignments (by simp) _ i (by omega)).trans
        ((hiZ i (by omega)).trans (((fillSetup_frame {c with pc:=0}).2.1 i (by omega)).trans (capture_high s i hi))))))
  · intro r hr
    exact (congrFun hEnd.2.1 r).trans ((congrFun (run_reals restoreAssignments {w with pc:=0}) r).trans
      ((hrW r (by omega)).trans ((congrFun (run_reals diagonalAssignments {z with pc:=0}) r).trans
        ((congrFun hrZ r).trans (((fillSetup_frame {c with pc:=0}).2.2 r hr).trans
          (congrFun (run_reals captureAssignments s) r))))))

theorem identityProgram_correct (s : MachineState) (hpc : s.pc=0) :
    ∃t f, execute identityProgram t s=some f ∧ Halted identityProgram f ∧
      t ≤ 6*s.indices 0*s.indices 0+4*s.indices 0+32 ∧ Output s f :=by
  obtain ⟨t,f,hr,ht,ho⟩:=identity_runs s hpc
  exact ⟨t,f,stages_execute hr,stages_halted hr,ht,ho⟩

end NLARootSeedIdentityMachine
end
