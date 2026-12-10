module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingFactorPencilWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Log NLARootBatch.Log.Pack NLAFFTClientCauchyDenseCanonicalData
def factorLog:=sequenceProgram buildFactors factorPencil

/-- Reconstruct the full growing pencil from the actual stride-6n+2 record bank,
then compact its two lists. All three output matrices refer to the incoming records. -/
theorem factor_executed_log (s:MachineState) (pc:s.pc=0)
    (live:recordBase (s.indices 130800) (s.indices 131202) (s.indices 130802+1)≤s.indices 31)
    (nodes:s.indices 131141+2*s.indices 130800≤s.indices 31)
    (x:s.indices 130803+2*s.indices 130800≤s.indices 31) (y:s.indices 130804+2*s.indices 130800≤s.indices 31):
    let a:=arenaOf _ _ _ _ live
    let terms:=fun i:Fin a.H=>storedTerm a.N (recordBase a.N a.B i.val) s.memory
    ∃ t f,execute factorLog t s=some f ∧ Halted factorLog f ∧
      t≤18+1+(factorsClock a+11)+1+NLALocalIterationLowAdjointProgram.clock a.H a.N+4400*(a.N+1)*(a.H+1)^2+46 ∧
      f.indices 184000=a.N ∧ f.indices 184001=a.H ∧
      ThinFactor (fun i j=>(terms j).a i) (f.indices 184020) (f.indices 184021) (f.indices 184022) f ∧
      ThinFactor ((fun i j=>(terms i).b j):Matrix (Fin a.H) (Fin a.N) ℂ)ᴴ (f.indices 132853) (f.indices 132854) (f.indices 132780) f ∧
      rawMatrix f.memory (f.indices 184004) a.H a.H=Matrix.diagonal (fun j=>(terms j).t) ∧
      f.indices 184004+2*a.H*a.H≤f.indices 31 ∧ s.indices 31≤f.indices 31 ∧
      (∀ z,z<s.indices 31 → f.memory z=s.memory z):=by
  intro a terms
  obtain ⟨u,b,eb,hb,cost,mem,_,_,ports,weights,rows,cols⟩:=build_from_log s pc live nodes x y
  let b0:MachineState:={b with pc:=0}
  have attr:ledgerTerms (storedTerm a.N a.B b.memory) (recordBase a.N a.B 1) (s.indices 130802) b.memory=terms:=by
    rw [bank_terms];funext i;exact old_record_frame b.memory s.memory mem live i.isLt
  rw [attr] at weights rows cols
  obtain ⟨v,f,ef,hf,time,dim,width,wptr,right,left,ws,grows,old,_⟩:=factor_pencil b0 rfl (by exact {ports with})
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
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ eb hb ef,halted_sequence _ _ _ hf,by omega,dim,width,right,left,?_,?_,
    low.trans grows,fun z hz=>(old z (hz.trans_le low)).trans (mem z hz)⟩
  · change rawMatrix f.memory (f.indices 184004) a.H a.H=_;rw [wptr];exact w.trans wval
  · change f.indices 184004+2*a.H*a.H≤f.indices 31;rw [wptr];exact ws.trans grows
end NLARootBatch.FactoredPerturbation
end
