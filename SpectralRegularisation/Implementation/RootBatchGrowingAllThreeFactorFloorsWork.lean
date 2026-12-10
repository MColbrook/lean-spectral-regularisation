module

public import SpectralRegularisation.Implementation.RootBatchGrowingSmallCoreFreshWordWork
public import SpectralRegularisation.Implementation.RootBatchGenuineGrowingNumeratorFloorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.FactoredPerturbation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log NLARootBatch.Log.Pack
/-- The growing-source subroutine reserves space for two dependent-column compactions
as well as the actual coefficient adjoint and both products. -/
theorem three_growing_sources_are_fresh (s f:MachineState) {t:ℕ} (pc:s.pc=0)
    (live:recordBase (s.indices 130800) (s.indices 131202) (s.indices 130802+1)≤s.indices 31)
    (nodes:s.indices 131141+2*s.indices 130800≤s.indices 31)
    (x:s.indices 130803+2*s.indices 130800≤s.indices 31) (y:s.indices 130804+2*s.indices 130800≤s.indices 31)
    (short:s.indices 130802+1≤s.indices 130800)
    (go:execute growingSourceProgram t s=some f)(done:Halted growingSourceProgram f):
    s.indices 31≤f.indices 181212 ∧ s.indices 31≤f.indices 181213 ∧ s.indices 31≤f.indices 17:=by
  let a:=arenaOf _ _ _ _ live
  obtain ⟨u,b,first,hb,ft,_,nn,kk,right,left,kw,weight,higher,_,freshR,freshL⟩:=logged_factors_with_lower_bounds s pc live nodes x y
  let c:MachineState:={b with pc:=0}
  let r:=c.indices 184020
  let l:=c.indices 132853
  have rr:r≤s.indices 130802+1:=right.2.2.1.trans (min_le_right ..)
  have ll:l≤s.indices 130802+1:=left.2.2.1.trans (min_le_right ..)
  have kr:c.indices 184001=a.H:=kk
  obtain ⟨v,d,second,hd,dt,_,_,_,_,_,keep,floor⟩:=small_core_above_entry c rfl
    (by rw [kr];exact right.2.1) (by rw [kr];exact weight) (by rw [kr];exact left.2.1)
  have mid:=execute_sequence factorLog smallCore _ _ _ _ _ first hb second
  have stop:=halted_sequence factorLog smallCore _ hd
  let reset:MachineState:={d with pc:=0}
  have pub:=program_correct publishGrowingSource reset rfl
  have tr:=execute_sequence fullLogFactorization (program publishGrowingSource) _ _ _ _ _ mid stop pub.1
  have eq:f=relocateState fullLogFactorization.length (run publishGrowingSource reset):=
    (execute_halted_trace_unique _ _ _ _ _ _ go tr done (halted_sequence _ _ _ pub.2.1)).2
  have savedR:d.indices 184021=b.indices 184021:=keep 184021 (by decide) (Or.inl (by decide))
  have savedL:d.indices 132854=b.indices 132854:=keep 132854 (by decide) (Or.inl (by decide))
  rw [eq];change s.indices 31≤(run publishGrowingSource reset).indices 181212 ∧ s.indices 31≤(run publishGrowingSource reset).indices 181213 ∧ s.indices 31≤(run publishGrowingSource reset).indices 17
  simpa [publishGrowingSource,run,applyAssignment,destination,value,reset,savedR,savedL] using And.intro freshR (And.intro freshL (higher.trans floor))
end NLARootBatch.FactoredPerturbation
end
