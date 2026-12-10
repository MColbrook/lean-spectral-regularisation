module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingNamedLogWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingPublishSourceWork
public import SpectralRegularisation.Implementation.RootAssemblyObservedGrowingSourceWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingRankPositivityWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLARootBatch.Log NLARootBatch.Log.Pack NLABalancedRecoveryStageSequence
  NLAFFTClientCauchyDenseCanonicalData NLARootBatch.ReferenceTransport NLARootBatch.ReferenceStarter
  NLARootIndividualReference NLARootLocalStagePotential NLAResolventTrueVectors NLANaturalIndexCode
open scoped BigOperators Matrix.Norms.L2Operator
def growingSourceProgram:=sequenceProgram fullLogFactorization (program publishGrowingSource)

/-- Starting at the actual log, this one program builds, rank-compacts, and publishes
both numerator arrays and their common small core. The spectral budget arguments
describe the tracked matrix and its prior accepted steps, independent of its factors. -/
theorem source_from_accepted_records {p:Parameters} {A base:CMatrix p.n} {j k bank:ℕ} {ref ready sel:MachineState}
    (obs:RoundObservation p A base j ref ready sel) (flag:sel.indices 114016=2) (s:MachineState) (pc:s.pc=0)
    (dim:s.indices 130800=p.n) (count:s.indices 130802=k) (addr:s.indices 131202=bank)
    (short:k+1≤p.n) (fuel:k≤T p) (live:recordBase p.n bank (k+1)≤s.indices 31)
    (nodes:s.indices 131141+2*p.n≤s.indices 31) (x:s.indices 130803+2*p.n≤s.indices 31) (y:s.indices 130804+2*p.n≤s.indices 31):
    let X:=physicalX p.n ref
    let W:=physicalW p.n ref
    let vals:=physicalValues p.n ref
    let head:=storedTerm p.n bank s.memory
    let B:=currentMatrix (X*(diagonal vals+coord head)*W) X W (recordBase p.n bank 1) k s.memory
    ‖B‖≤2 → G0 p≤‖B.charpoly.discr‖ →
    (∀ i,((2:ℝ)^(starterEvaluationBits p+k*(60*p.L)))⁻¹≤‖B.charpoly.eval (vals i)‖) →
    ∃ (t r l:ℕ) (f:MachineState) (D:SourceData p.n r l),execute growingSourceProgram t s=some f ∧ Halted growingSourceProgram f ∧
      t≤10000*(p.n+1)*(k+2)^2+12 ∧ 0<r ∧ r≤k+1 ∧ 0<l ∧ l≤k+1 ∧
      D.B=B ∧ D.X₀=X ∧ D.W₀=W ∧ D.eigenvals=vals ∧ D.H=H p ∧
      f.indices 0=p.n ∧ f.indices 1=r ∧ f.indices 2=l ∧ NumeratorInputs D (f.indices 31) f ∧
      rawMatrix f.memory (f.indices 16) p.n r=D.Q ∧ rawMatrix f.memory (f.indices 17) r l=D.F ∧
      rawMatrix f.memory (f.indices 18) p.n l=D.S ∧ f.indices 17+2*r*l≤f.indices 31 ∧
      s.indices 31≤f.indices 31 ∧ (∀ z,z<s.indices 31 → f.memory z=s.memory z):=by
  intro X W vals head B norm discr floors
  let terms:=fun i:Fin (k+1)=>storedTerm p.n (recordBase p.n bank i.val) s.memory
  let M:=∑i,coord (terms i)
  obtain ⟨u,b,r,l,Q,F,S,ex,hb,time,nn,kk,rr,ll,fac,grow,old⟩:=named_log_factorization s pc dim count addr short live nodes x y
  have action:W*(B-physicalB p.n ref)*X=M:=by
    have h:=bank_coordinate_difference X W vals bank k s.memory obs.left_inverse
    have diag:physicalB p.n ref=X*diagonal vals*W:=obs.diagonalization
    change W*(B-physicalB p.n ref)*X=∑i,coord (terms i)
    rw [diag]
    exact h.trans (bank_coordinate_sum terms)
  obtain ⟨D,db,dq,df,ds,dx,dw,de,dh,_,_⟩:=observed_growing_source_data obs flag B Q F S _ _ fac.rle fac.lle
    fac.qNorm fac.sNorm fac.qGram fac.sGram fac.qLower fac.sLower (action.trans fac.matrix) norm discr fuel floors
  let b0:MachineState:={b with pc:=0}
  have liveF:StoredFactorization M r l D.Q D.F D.S b0:=by rw [dq,df,ds];exact {fac with}
  obtain ⟨out,ep,hp,num,nw,rw',lw,qwords,fwords,swords,fspan,fr,mem,_,_⟩:=publish_actual_source D b0 rfl nn liveF
  let out0:=relocateState fullLogFactorization.length out
  have numf:NumeratorInputs D (out0.indices 31) out0:=by change NumeratorInputs D (out.indices 31) out0;rw [fr];exact {num with}
  have flags:=source_ranks_positive D
  refine ⟨_,r,l,out0,D,execute_sequence _ _ _ _ _ _ _ ex hb ep,halted_sequence _ _ _ hp,by omega,flags.1,rr,flags.2,ll,
    db,dx,dw,de,dh,nw,rw',lw,numf,qwords,fwords,swords,fspan.trans_eq fr.symm,grow.trans_eq fr.symm,?_⟩
  intro z hz;exact (congrFun mem z).trans (old z hz)
end NLARootBatch.FactoredPerturbation
end
