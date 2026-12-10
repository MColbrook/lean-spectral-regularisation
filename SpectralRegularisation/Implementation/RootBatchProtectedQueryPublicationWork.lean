module

public import SpectralRegularisation.Implementation.RootBatchRankSourceOriginalPortFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.LaneGuard
theorem protected_query_publication {q w t u:ℕ}(sch:NLAFixedRankMatrix.Scheme q w){a raw f:MachineState}
    (run:execute (actualRankSources sch) t {a with pc:=0}=some raw)(stop:Halted (actualRankSources sch) raw)
    (out:execute (sourcesForCompleteAtlas sch) u {a with pc:=0}=some f)(halt:Halted (sourcesForCompleteAtlas sch) f):
    f.indices 113707=raw.indices 113707:=by
  have sm:∀i∈sourceAndDirectoryPorts,i<220000:=by decide +kernel
  obtain ⟨g,ex,hg,_,ix,_⟩:=protect_many (s:=a) run stop sourceAndDirectoryPorts sm
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ out ex halt hg).2
  rw [eq,ix 113707 (by decide),if_neg (by decide : 113707∉sourceAndDirectoryPorts)]
end NLARootBatch.ReferenceStarter
end
