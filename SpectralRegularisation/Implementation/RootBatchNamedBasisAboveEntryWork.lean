module

public import SpectralRegularisation.Implementation.RootBatchGrowingBasisFreshOutputWork
public import SpectralRegularisation.Implementation.RootBatchOrdinaryGrowingSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.FactoredPerturbation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Packed
open NLALocalIterationLowNumeratorInitializationProgram
theorem group_basis_is_fresh (a f:MachineState) {t:ℕ} (pc:a.pc=0)
    (span:a.indices 15+2*(a.indices 0*a.indices 1)≤a.indices 31)
    (run:execute prepareGroupFactor t a=some f)(done:Halted prepareGroupFactor f):
    a.indices 31≤f.indices 132854:=by
  obtain ⟨u,b,q,ex,hb,_,_,_,_,_,res⟩:=construct_group_factors_with_output a pc span
  obtain ⟨v,g,go,hg,_,_,_,_,_,_,_,_,_,_,_,fresh⟩:=convert_with_fresh_basis a b q res
  have tr:=execute_sequence _ _ _ _ _ _ _ ex hb go
  have hd:=halted_sequence NLALocalIterationLowNumeratorCompactedProgram.compactedProgram convertAndPublish _ hg
  have same: f=relocateState _ g:=(execute_halted_trace_unique _ _ _ _ _ _ run tr done hd).2
  rw [same];exact fresh
theorem named_basis_is_fresh (s f:MachineState) {t n k src:ℕ} (pc:s.pc=0)
    (rows:s.indices 184000=n)(width:s.indices 184001=k)(p:s.indices 184010=src)
    (span:src+2*(n*k)≤s.indices 31)(run0:execute namedFactor t s=some f)(done:Halted namedFactor f):
    s.indices 31≤f.indices 132854:=by
  let a:=run factorArgs s
  let b:MachineState:={a with pc:=0}
  have data:b.indices 0=n ∧ b.indices 1=k ∧ b.indices 15=src ∧ b.indices 31=s.indices 31:=by
    simp [b,a,factorArgs,run,applyAssignment,destination,value,Function.update,rows,width,p]
  have live:b.indices 15+2*(b.indices 0*b.indices 1)≤b.indices 31:=by simpa [data.1,data.2.1,data.2.2.1,data.2.2.2] using span
  obtain ⟨v,c,r,go,hc,_⟩:=factor_ordinary_source b rfl live
  have size:=group_basis_is_fresh b c rfl live go hc
  have ex:=program_correct factorArgs s pc
  have tr:=execute_sequence _ _ _ _ _ _ _ ex.1 ex.2.1 go
  have eq: f=relocateState _ c:=(execute_halted_trace_unique _ _ _ _ _ _ run0 tr done (halted_sequence _ _ _ hc)).2
  rw [eq];change s.indices 31≤c.indices 132854
  simpa only [data.1,data.2.1,data.2.2.2] using size
end NLARootBatch.FactoredPerturbation
end
