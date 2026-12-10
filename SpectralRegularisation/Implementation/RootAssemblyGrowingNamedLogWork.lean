module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingLogTariffWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLARootBatch.Log NLARootBatch.Log.Pack NLAFFTClientCauchyDenseCanonicalData NLABalancedRecoveryStageSequence
open scoped BigOperators
/-- Uniform clock in named dimensions for the actual complete log factorization. -/
theorem named_log_factorization {n k g:ℕ} (s:MachineState) (pc:s.pc=0)
    (dim:s.indices 130800=n) (rank:s.indices 130802=k) (ptr:s.indices 131202=g)
    (limit:k+1≤n) (live:recordBase n g (k+1)≤s.indices 31)
    (nodes:s.indices 131141+2*n≤s.indices 31) (x:s.indices 130803+2*n≤s.indices 31) (y:s.indices 130804+2*n≤s.indices 31):
    let terms:=fun i:Fin (k+1)=>storedTerm n (recordBase n g i.val) s.memory
    ∃ t f r l Q F S,execute fullLogFactorization t s=some f ∧ Halted fullLogFactorization f ∧
      t≤10000*(n+1)*(k+2)^2 ∧ f.indices 184000=n ∧ f.indices 184001=k+1 ∧ r≤k+1 ∧ l≤k+1 ∧ StoredFactorization (∑i,coord (terms i)) r l Q F S f ∧
      s.indices 31≤f.indices 31 ∧ (∀ z,z<s.indices 31 → f.memory z=s.memory z):=by
  subst n;subst k;subst g;intro terms
  let a:=arenaOf _ _ _ _ live
  obtain ⟨u,b,ex,hb,time,nn,kk,right,left,kw,ws,grow,mem⟩:=factor_executed_log s pc live nodes x y
  let b0:MachineState:={b with pc:=0}
  have lowRight:b0.indices 184020≤a.H:=right.2.2.1.trans (min_le_right ..)
  have lowLeft:b0.indices 132853≤a.H:=left.2.2.1.trans (min_le_right ..)
  obtain ⟨v,f,Q,F,S,ef,hf,price,res,grows,old⟩:=stored_core_of_compacted (logRight terms) (logLeft terms)ᴴ (logWeight terms)
    b0 rfl kk right left kw ws
  change StoredFactorization (logRight terms*logWeight terms*((logLeft terms)ᴴ)ᴴ) _ _ Q F S f at res
  rw [Matrix.conjTranspose_conjTranspose,bank_coordinate_sum] at res
  change u≤18+1+(factorsClock a+11)+1+NLALocalIterationLowAdjointProgram.clock a.H a.N+4400*(a.N+1)*(a.H+1)^2+46 at time
  have header0:f.indices 184000=b0.indices 184000:=by
    apply execute_keeps_index _ _ _ _ _ _ ef
    unfold programKeepsIndex
    decide +kernel
  have header1:f.indices 184001=b0.indices 184001:=by
    apply execute_keeps_index _ _ _ _ _ _ ef
    unfold programKeepsIndex
    decide +kernel
  have bill:=record_factor_tariff a (b0.indices 184020) (b0.indices 132853) lowRight lowLeft limit
  have paid:u+1+v≤10000*(a.N+1)*(a.H+1)^2:=by
    change v≤smallCoreClock (b0.indices 184020) (b0.indices 132853) a.H at price
    omega
  refine ⟨_,_,b0.indices 184020,b0.indices 132853,Q,F,S,execute_sequence _ _ _ _ _ _ _ ex hb ef,halted_sequence _ _ _ hf,(by simpa only [a,arenaOf,Nat.add_assoc] using paid),header0.trans nn,header1.trans kk,
    lowRight,lowLeft,(by exact {res with}),grow.trans grows,fun z hz=>(old z (hz.trans_le grow)).trans (mem z hz)⟩
end NLARootBatch.FactoredPerturbation
end
