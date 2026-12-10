module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingStoredCoreWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingLoggedFactorsWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingBankCoordinatesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Log NLARootBatch.Log.Pack NLAFFTClientCauchyDenseCanonicalData
open scoped BigOperators
def fullLogFactorization:=sequenceProgram factorLog smallCore

/-- A single program reads the actual records of all accepted updates and
returns the paper's compressed two-sided factorization, core and Gram bounds. -/
theorem compressed_actual_log (s:MachineState) (pc:s.pc=0)
    (live:recordBase (s.indices 130800) (s.indices 131202) (s.indices 130802+1)≤s.indices 31)
    (nodes:s.indices 131141+2*s.indices 130800≤s.indices 31)
    (x:s.indices 130803+2*s.indices 130800≤s.indices 31) (y:s.indices 130804+2*s.indices 130800≤s.indices 31):
    let a:=arenaOf _ _ _ _ live
    let terms:=fun i:Fin a.H=>storedTerm a.N (recordBase a.N a.B i.val) s.memory
    ∃ t f r l Q F S,execute fullLogFactorization t s=some f ∧ Halted fullLogFactorization f ∧
      t≤18+1+(factorsClock a+11)+1+NLALocalIterationLowAdjointProgram.clock a.H a.N+4400*(a.N+1)*(a.H+1)^2+47+smallCoreClock r l a.H ∧
      r≤a.H ∧ l≤a.H ∧ StoredFactorization (∑i,coord (terms i)) r l Q F S f ∧
      s.indices 31≤f.indices 31 ∧ (∀ z,z<s.indices 31 → f.memory z=s.memory z):=by
  intro a terms
  obtain ⟨u,b,ex,hb,time,nn,kk,right,left,kw,ws,grow,mem⟩:=factor_executed_log s pc live nodes x y
  let b0:MachineState:={b with pc:=0}
  have lowRight:b0.indices 184020≤a.H:=right.2.2.1.trans (min_le_right ..)
  have lowLeft:b0.indices 132853≤a.H:=left.2.2.1.trans (min_le_right ..)
  obtain ⟨v,f,Q,F,S,ef,hf,price,res,grows,old⟩:=stored_core_of_compacted (logRight terms) (logLeft terms)ᴴ (logWeight terms)
    b0 rfl kk right left kw ws
  change StoredFactorization (logRight terms*logWeight terms*((logLeft terms)ᴴ)ᴴ) _ _ Q F S f at res
  rw [Matrix.conjTranspose_conjTranspose,bank_coordinate_sum] at res
  change u≤18+1+(factorsClock a+11)+1+NLALocalIterationLowAdjointProgram.clock a.H a.N+4400*(a.N+1)*(a.H+1)^2+46 at time
  refine ⟨_,_,b0.indices 184020,b0.indices 132853,Q,F,S,execute_sequence _ _ _ _ _ _ _ ex hb ef,halted_sequence _ _ _ hf,by omega,
    lowRight,lowLeft,(by exact {res with}),grow.trans grows,fun z hz=>(old z (hz.trans_le grow)).trans (mem z hz)⟩
end NLARootBatch.FactoredPerturbation
end
