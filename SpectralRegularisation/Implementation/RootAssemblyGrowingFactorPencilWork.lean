module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingBothThinFactorsWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingPencilListsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAFFTClientCauchyDenseCanonicalData
  NLARootBatch.Log NLARootBatch.Log.Pack

def factorPencil:=sequenceProgram prepareBothLists twoFactors

/-- A live ordinary pencil gives exact compacted left/right families and both
actual coefficient matrices in one state. The diagonal weight array is retained. -/
theorem factor_pencil {n k nodes K L R x y F:ℕ} (s:MachineState) (pc:s.pc=0)
    (p:PencilPorts n k nodes K L R x y F s):
    ∃ t f,execute factorPencil t s=some f ∧ Halted factorPencil f ∧
      t≤NLALocalIterationLowAdjointProgram.clock k n+4400*(n+1)*(k+1)^2+46 ∧
      f.indices 184000=n ∧ f.indices 184001=k ∧ f.indices 184004=K ∧
      ThinFactor (rawMatrix s.memory R n k) (f.indices 184020) (f.indices 184021) (f.indices 184022) f ∧
      ThinFactor (rawMatrix s.memory L k n)ᴴ (f.indices 132853) (f.indices 132854) (f.indices 132780) f ∧
      K+2*k*k≤F ∧ F≤f.indices 31 ∧ (∀ z,z<F → f.memory z=s.memory z) ∧
      (∀ i:ℕ,184200 ≤ i → f.indices i=s.indices i):=by
  obtain ⟨u,a,ep,ha,time,dim,width,weight,rptr,lptr,top,lwords,rspan,lspan,mem,frame⟩:=prepare_both_lists s pc p
  let a0:MachineState:={a with pc:=0}
  obtain ⟨v,b,ex,hb,price,right,left,grows,old,keep⟩:=factor_both_sources a0 rfl dim width rptr rfl rspan lspan
  have f0:F≤a.indices 31:=by rw [top];unfold adjointEnd adjointDest;omega
  have rwords:rawMatrix a0.memory R n k=rawMatrix s.memory R n k:=NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ mem p.rightLive
  rw [rwords] at right
  change ThinFactor (rawMatrix a.memory (a.indices 184103) n k) _ _ _ _ at left
  rw [lwords] at left
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ep ha ex,halted_sequence _ _ _ hb,by omega,
    (keep _ (by decide) (by decide)).trans dim,(keep _ (by decide) (by decide)).trans width,
    (keep _ (by decide) (by decide)).trans weight,right,left,p.weightLive,f0.trans grows,?_,?_⟩
  · intro z hz;exact (old z (hz.trans_le f0)).trans (mem z hz)
  · intro i hi
    apply (keep _ (by omega) (by simp;omega)).trans (frame _ hi)
end NLARootBatch.FactoredPerturbation
end
