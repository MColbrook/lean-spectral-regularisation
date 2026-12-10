module

public import SpectralRegularisation.Implementation.RootBatchGrowingLoggedFactorWorkspaceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.FactoredPerturbation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log NLARootBatch.Log.Pack
/-- The growing-source subroutine reserves space for two dependent-column compactions
as well as the actual coefficient adjoint and both products. -/
theorem growing_workspace_of_records (s f:MachineState) {t:ℕ} (pc:s.pc=0)
    (live:recordBase (s.indices 130800) (s.indices 131202) (s.indices 130802+1)≤s.indices 31)
    (nodes:s.indices 131141+2*s.indices 130800≤s.indices 31)
    (x:s.indices 130803+2*s.indices 130800≤s.indices 31) (y:s.indices 130804+2*s.indices 130800≤s.indices 31)
    (short:s.indices 130802+1≤s.indices 130800)
    (go:execute growingSourceProgram t s=some f)(done:Halted growingSourceProgram f):
    ∃r l,r≤s.indices 130802+1 ∧ l≤s.indices 130802+1 ∧
      f.indices 31=growingSourceFront (s.indices 31) (s.indices 130800) (s.indices 130802+1) r l ∧
      f.indices 31≤s.indices 31+500*(s.indices 130800+1)*(s.indices 130802+2):=by
  let a:=arenaOf _ _ _ _ live
  obtain ⟨u,b,first,hb,ft,_,nn,kk,right,left,kw,weight,_,_⟩:=logged_factors_workspace s pc live nodes x y
  let c:MachineState:={b with pc:=0}
  let r:=c.indices 184020
  let l:=c.indices 132853
  have rr:r≤s.indices 130802+1:=right.2.2.1.trans (min_le_right ..)
  have ll:l≤s.indices 130802+1:=left.2.2.1.trans (min_le_right ..)
  have kr:c.indices 184001=a.H:=kk
  obtain ⟨v,d,second,hd,dt,_⟩:=small_core_workspace c rfl
    (by rw [kr];exact right.2.1) (by rw [kr];exact weight) (by rw [kr];exact left.2.1)
  have mid:=execute_sequence factorLog smallCore _ _ _ _ _ first hb second
  have stop:=halted_sequence factorLog smallCore _ hd
  let reset:MachineState:={d with pc:=0}
  have pub:=program_correct publishGrowingSource reset rfl
  have tr:=execute_sequence fullLogFactorization (program publishGrowingSource) _ _ _ _ _ mid stop pub.1
  have eq:f=relocateState fullLogFactorization.length (run publishGrowingSource reset):=
    (execute_halted_trace_unique _ _ _ _ _ _ go tr done (halted_sequence _ _ _ pub.2.1)).2
  have unchanged:(run publishGrowingSource reset).indices 31=d.indices 31:=by
    apply run_index_outside;intro w hw hw31
    have : 31∈publishGrowingSource.map destination:=List.mem_map.mpr ⟨w,hw,hw31.symm⟩
    exact (by decide : 31∉publishGrowingSource.map destination) this
  have size:f.indices 31=growingSourceFront (s.indices 31) (s.indices 130800) (s.indices 130802+1) r l:=by
    rw [eq];change (run publishGrowingSource reset).indices 31=_
    rw [unchanged,dt,kr,show c.indices 31=logFactorFront (s.indices 31) a.N a.H from ft];rfl
  refine ⟨r,l,rr,ll,size,?_⟩
  rw [size];exact growing_source_front_bound _ _ _ _ _ short rr ll
end NLARootBatch.FactoredPerturbation
end
