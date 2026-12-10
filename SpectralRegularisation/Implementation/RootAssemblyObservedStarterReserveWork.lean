module

public import SpectralRegularisation.Implementation.RootBatchPencilReserveSeedWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentFlatNumeratorStoreWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAResolventTrueVectors NLAIndividualMatrixVector
  NLARootOldPoleOneColumn NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.ReferenceTransport
/-- Save the physically attained rank-one source in the head of the
reserved batch log, keeping the previously installed raw numerator addresses. -/
theorem reserve_real_starter {n G:ℕ} (D:SourceData n 1 1) (s:MachineState) (pc:s.pc=0)
    (dim:s.indices 0=n) (span:s.indices 17+2*n≤s.indices 31)
    (q:D.Q=column (readVector n s.memory (s.indices 17))) (v:D.S=column (readVector n s.memory (s.indices 17)))
    (coreW:D.F=core (s.registers 106165))
    (real:∀i:Fin n,star (readVector n s.memory (s.indices 17) i)=readVector n s.memory (s.indices 17) i)
    (num:NumeratorInputs D G s) (inside:G≤s.indices 31):
    ∃ t f,execute seedAndRoom t s=some f ∧ Halted seedAndRoom f ∧ t≤36*n+114 ∧
      f.indices 131202=s.indices 31 ∧ f.indices 130800=n ∧ f.indices 130801=recordBase n (s.indices 31) 1 ∧
      f.indices 130802=0 ∧ f.indices 107710=s.indices 107710 ∧ f.indices 31=recordBase n (s.indices 31) (s.indices 107710+1) ∧
      (∀j,j<s.indices 107710 → recordBase n (recordBase n (s.indices 31) 1) j+6*n+2≤f.indices 31) ∧
      (∀z,z<s.indices 31 → f.memory z=s.memory z) ∧ NumeratorInputs D G f ∧
      D.B=D.X₀*(Matrix.diagonal D.eigenvals+coord (storedTerm n (s.indices 31) f.memory))*D.W₀:=by
  obtain ⟨u,b,eb,hb,time,dn,_,bank,pending,zero,top,low,term⟩:=seed_bank_execute D s pc dim span q v coreW real
  let b0:MachineState:={b with pc:=0}
  obtain ⟨f,eg,hg,_,book,nd,pb,ct,capacity,front,mem,room⟩:=reserve_pending b0 rfl dn bank (top.trans pending)
  have cap:b0.indices 107710=s.indices 107710:=by change b.indices 107710=s.indices 107710;exact seed_capacity_frame eb
  rw [cap] at capacity front room
  let final:=relocateState seedBankCode.length f
  have exec:execute seedAndRoom (u+1+13) s=some final:=execute_sequence _ _ _ _ _ _ _ eb hb eg
  have oldWords(z:ℕ)(hz:z<s.indices 31):final.memory z=s.memory z:=(congrFun mem z).trans (low z hz)
  have freeze(i:ℕ)(hi:i∈[181210,181211,181212,181213]): final.indices i=s.indices i:=by
    apply execute_keeps_index seedAndRoom i _ s final _ exec
    simp at hi;rcases hi with rfl|rfl|rfl|rfl <;> unfold programKeepsIndex <;> decide +kernel
  have ns:=num.transport (g:=final) (fun z hz=>oldWords _ (hz.trans_le inside)) freeze
  refine ⟨_,final,exec,halted_sequence _ _ _ hg,by omega,book,nd,pb,ct,capacity,front,room,oldWords,ns,?_⟩
  change D.B=D.X₀*(Matrix.diagonal D.eigenvals+coord (storedTerm n (s.indices 31) f.memory))*D.W₀
  rw [mem];change D.B=D.X₀*(Matrix.diagonal D.eigenvals+coord (storedTerm n (s.indices 31) b.memory))*D.W₀
  rw [term];exact initial_coordinate D _ _
end NLARootBatch.ReferenceStarter
end
