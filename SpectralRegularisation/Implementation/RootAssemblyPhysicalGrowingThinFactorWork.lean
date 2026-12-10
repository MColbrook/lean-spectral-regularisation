module

public import SpectralRegularisation.Implementation.RootAssemblyCompactedThinGramWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed
  NLALocalIterationLowNumeratorCompactedProgram NLALocalIterationLowNumeratorCompactionMeaning
  NLALocalIterationLowNumeratorFactorization NLALocalIterationLowNumeratorGSData
  NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator BigOperators

/-- Fixed exact Gram-Schmidt and rank compaction on an arbitrary n-by-k
matrix in ordinary words. Both factors refer to its actual final memory. -/
theorem factor_ordinary_source (a:MachineState) (pc:a.pc=0)
    (span:a.indices 15+2*(a.indices 0*a.indices 1)≤a.indices 31):
    ∃ t f r,execute prepareGroupFactor t a=some f ∧ Halted prepareGroupFactor f ∧
      t≤2200*(a.indices 0+1)*(a.indices 1+1)^2 ∧ r≤min (a.indices 0) (a.indices 1) ∧
      f.indices 132852=a.indices 0 ∧ f.indices 132853=r ∧ f.indices 143000=a.indices 1 ∧
      f.indices 132854+2*(a.indices 0*r)≤f.indices 31 ∧ f.indices 132780+2*r*(a.indices 1)≤f.indices 31 ∧
      a.indices 31≤f.indices 31 ∧ (∀ z,z<a.indices 31 → f.memory z=a.memory z) ∧
      let q:=rawMatrix f.memory (f.indices 132854) (a.indices 0) r
      let c:=rawMatrix f.memory (f.indices 132780) r (a.indices 1)
      rawMatrix a.memory (a.indices 15) (a.indices 0) (a.indices 1)=q*c ∧
      qᴴ*q=diagonal (fun i=>(columnSquare q i:ℂ)) ∧ (∀ i,(1/4:ℝ)≤columnSquare q i ∧ columnSquare q i≤1) ∧ ‖q‖≤1:=by
  obtain ⟨u,b,r,e,h,_,_,_,_,_,res⟩:=construct_group_factors_with_output a pc span
  obtain ⟨v,g,ex,hg,_,dimp,rankp,widthp,ptr,_,room,roomH,rq,rh,_⟩:=convert_factor a b r res
  obtain ⟨t,f,r',run,halt,time,bound,dim,rank,width,_,uSpan,hSpan,_,_,mem,grow⟩:=ordinary_group_factors a pc span
  have sequenceRun:=execute_sequence _ _ _ _ _ _ _ e h ex
  have sequenceHalt:Halted prepareGroupFactor (relocateState compactedProgram.length g):=halted_sequence _ _ _ hg
  have fg:f=relocateState compactedProgram.length g:=(execute_halted_trace_unique _ _ _ _ _ _ run sequenceRun halt sequenceHalt).2
  have rr:r'=r:=rank.symm.trans (fg ▸ rankp)
  rw [rr] at bound rank uSpan
  let q:=rawMatrix f.memory (f.indices 132854) (a.indices 0) r
  let c:=rawMatrix f.memory (f.indices 132780) r (a.indices 1)
  have qi:q=U a r b:=by
    ext i j
    change NLAPolynomialDegree.readComplex f.memory (f.indices 132854) (i.val*r+j.val)=_
    rw [fg];exact rq _ i.isLt _ j.isLt
  have ci:c=H a r b:=by
    ext i j
    change NLAPolynomialDegree.readComplex f.memory (f.indices 132780) (i.val*a.indices 1+j.val)=_
    rw [fg];exact rh _ i.isLt _ j.isLt
  have fac:rawMatrix a.memory (a.indices 15) (a.indices 0) (a.indices 1)=q*c:=by rw [qi,ci];exact res.factors.factor
  have gram:qᴴ*q=diagonal (fun i=>(columnSquare q i:ℂ)):=compacted_gram q (by rw [qi];exact res.factors.orthogonal)
  have norms(i:Fin r):(1/4:ℝ)≤columnSquare q i ∧ columnSquare q i≤1:=by
    rw [qi,←res.factors.norms_actual i]
    exact ⟨(by norm_num:(1/4:ℝ)≤64/81).trans (res.factors.norms_window i).1,(res.factors.norms_window i).2⟩
  have hh:2*r*a.indices 1≤2*a.indices 1*a.indices 1:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (bound.trans (min_le_right ..)))
  exact ⟨t,f,r,run,halt,time,bound,dim,rank,width,uSpan,by omega,grow,mem,fac,gram,norms,compacted_opNorm q gram (fun i=>(norms i).2)⟩
end NLARootBatch.FactoredPerturbation
end
