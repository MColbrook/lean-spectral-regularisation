module

public import SpectralRegularisation.Implementation.RootBatchTwoFreshBasisOutputsWork
public import SpectralRegularisation.Implementation.RootBatchGrowingBothFactorWorkspaceWork
public import SpectralRegularisation.Implementation.RootBatchGrowingSourceWorkspaceBudgetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAFFTClientCauchyDenseCanonicalData
  NLARootBatch.Log NLARootBatch.Log.Pack

/-- Workspace refinement of the checked RootAssemblyGrowingFactorPencilWork.factor_pencil execution. -/
theorem factor_pencil_lower_bounds {n k nodes K L R x y F:ℕ} (s:MachineState) (pc:s.pc=0)
    (p:PencilPorts n k nodes K L R x y F s):
    ∃ t f,execute factorPencil t s=some f ∧ Halted factorPencil f ∧
      f.indices 31=adjointEnd F k n+2*NLALocalIterationLowNumeratorInitializationProgram.arenaWords n k ∧
      t≤NLALocalIterationLowAdjointProgram.clock k n+4400*(n+1)*(k+1)^2+46 ∧
      f.indices 184000=n ∧ f.indices 184001=k ∧ f.indices 184004=K ∧
      ThinFactor (rawMatrix s.memory R n k) (f.indices 184020) (f.indices 184021) (f.indices 184022) f ∧
      ThinFactor (rawMatrix s.memory L k n)ᴴ (f.indices 132853) (f.indices 132854) (f.indices 132780) f ∧
      K+2*k*k≤F ∧ F≤f.indices 31 ∧ (∀ z,z<F → f.memory z=s.memory z) ∧
      (∀ i:ℕ,184200 ≤ i → f.indices i=s.indices i) ∧ F≤f.indices 184021 ∧ F≤f.indices 132854:=by
  obtain ⟨u,a,ep,ha,time,dim,width,weight,rptr,lptr,top,lwords,rspan,lspan,mem,frame⟩:=prepare_both_lists s pc p
  let a0:MachineState:={a with pc:=0}
  obtain ⟨v,b,ex,hb,twice,price,right,left,grows,old,keep,freshR,freshL⟩:=two_factors_with_lower_bounds a0 rfl dim width rptr rfl rspan lspan
  have f0:F≤a.indices 31:=by rw [top];unfold adjointEnd adjointDest;omega
  have rwords:rawMatrix a0.memory R n k=rawMatrix s.memory R n k:=NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ mem p.rightLive
  rw [rwords] at right
  change ThinFactor (rawMatrix a.memory (a.indices 184103) n k) _ _ _ _ at left
  rw [lwords] at left
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ep ha ex,halted_sequence _ _ _ hb,?_,by omega,
    (keep _ (by decide) (by decide)).trans dim,(keep _ (by decide) (by decide)).trans width,
    (keep _ (by decide) (by decide)).trans weight,right,left,p.weightLive,f0.trans grows,?_,?_,f0.trans freshR,f0.trans freshL⟩
  · change b.indices 31=_;rw [twice,show a0.indices 31=adjointEnd F k n from top]
  · intro z hz;exact (old z (hz.trans_le f0)).trans (mem z hz)
  · intro i hi
    apply (keep _ (by omega) (by simp;omega)).trans (frame _ hi)
end NLARootBatch.FactoredPerturbation
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Log NLARootBatch.Log.Pack NLAFFTClientCauchyDenseCanonicalData
/-- Workspace refinement of the checked RootAssemblyGrowingLoggedFactorsWork.factor_executed_log execution. -/
theorem logged_factors_with_lower_bounds (s:MachineState) (pc:s.pc=0)
    (live:recordBase (s.indices 130800) (s.indices 131202) (s.indices 130802+1)≤s.indices 31)
    (nodes:s.indices 131141+2*s.indices 130800≤s.indices 31)
    (x:s.indices 130803+2*s.indices 130800≤s.indices 31) (y:s.indices 130804+2*s.indices 130800≤s.indices 31):
    let a:=arenaOf _ _ _ _ live
    let terms:=fun i:Fin a.H=>storedTerm a.N (recordBase a.N a.B i.val) s.memory
    ∃ t f,execute factorLog t s=some f ∧ Halted factorLog f ∧
      f.indices 31=logFactorFront (s.indices 31) a.N a.H ∧
      t≤18+1+(factorsClock a+11)+1+NLALocalIterationLowAdjointProgram.clock a.H a.N+4400*(a.N+1)*(a.H+1)^2+46 ∧
      f.indices 184000=a.N ∧ f.indices 184001=a.H ∧
      ThinFactor (fun i j=>(terms j).a i) (f.indices 184020) (f.indices 184021) (f.indices 184022) f ∧
      ThinFactor ((fun i j=>(terms i).b j):Matrix (Fin a.H) (Fin a.N) ℂ)ᴴ (f.indices 132853) (f.indices 132854) (f.indices 132780) f ∧
      rawMatrix f.memory (f.indices 184004) a.H a.H=Matrix.diagonal (fun j=>(terms j).t) ∧
      f.indices 184004+2*a.H*a.H≤f.indices 31 ∧ s.indices 31≤f.indices 31 ∧
      (∀ z,z<s.indices 31 → f.memory z=s.memory z) ∧ s.indices 31≤f.indices 184021 ∧ s.indices 31≤f.indices 132854:=by
  intro a terms
  obtain ⟨u,b,eb,hb,cost,mem,_,_,ports,weights,rows,cols⟩:=build_from_log s pc live nodes x y
  let b0:MachineState:={b with pc:=0}
  have attr:ledgerTerms (storedTerm a.N a.B b.memory) (recordBase a.N a.B 1) (s.indices 130802) b.memory=terms:=by
    rw [bank_terms];funext i;exact old_record_frame b.memory s.memory mem live i.isLt
  rw [attr] at weights rows cols
  obtain ⟨v,f,ef,hf,top,time,dim,width,wptr,right,left,ws,grows,old,_,freshR,freshL⟩:=factor_pencil_lower_bounds b0 rfl (by exact {ports with})
  have cm:rawMatrix b0.memory a.R a.N a.H=(fun i j=>(terms j).a i):=cols
  have rm:rawMatrix b0.memory a.L a.H a.N=(fun i j=>(terms i).b j):=rows
  rw [cm] at right
  rw [rm] at left
  have low:s.indices 31≤a.R+2*a.N*a.H:=by dsimp [a,arenaOf];omega
  have w:rawMatrix f.memory a.K a.H a.H=rawMatrix b0.memory a.K a.H a.H:=
    NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ old ws
  have wval:rawMatrix b0.memory a.K a.H a.H=diagonal (fun i=>(terms i).t):=weights
  change u≤18+1+(factorsClock a+11) at cost
  change v≤NLALocalIterationLowAdjointProgram.clock a.H a.N+4400*(a.N+1)*(a.H+1)^2+46 at time
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ eb hb ef,halted_sequence _ _ _ hf,?_,by omega,dim,width,right,left,?_,?_,
    low.trans grows,(fun z hz=>(old z (hz.trans_le low)).trans (mem z hz)),low.trans freshR,low.trans freshL⟩
  · change f.indices 31=logFactorFront _ _ _
    rw [top,logFactorFront]
    exact congrArg (fun x=>adjointEnd x a.H a.N+2*NLALocalIterationLowNumeratorInitializationProgram.arenaWords a.N a.H) (NLARootBatch.Log.Pack.pencil_workspace _ _ _ _ live)
  · change rawMatrix f.memory (f.indices 184004) a.H a.H=_;rw [wptr];exact w.trans wval
  · change f.indices 184004+2*a.H*a.H≤f.indices 31;rw [wptr];exact ws.trans grows
end NLARootBatch.FactoredPerturbation
end
