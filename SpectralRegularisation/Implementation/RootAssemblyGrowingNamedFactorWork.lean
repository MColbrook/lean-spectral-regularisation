module

public import SpectralRegularisation.Implementation.RootAssemblyPhysicalGrowingThinFactorWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingFactorRegisterFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLARootBatch.Packed NLALocalIterationLowNumeratorFactorization NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator

def ThinFactor {n k:ℕ} (M:Matrix (Fin n) (Fin k) ℂ) (r output coeff:ℕ) (f:MachineState):Prop:=
  let Q:=rawMatrix f.memory output n r
  let K:=rawMatrix f.memory coeff r k
  output+2*(n*r)≤f.indices 31 ∧ coeff+2*r*k≤f.indices 31 ∧ r≤min n k ∧ M=Q*K ∧
    Qᴴ*Q=diagonal (fun i=>(columnSquare Q i:ℂ)) ∧ (∀ i,(1/4:ℝ)≤columnSquare Q i ∧ columnSquare Q i≤1) ∧ ‖Q‖≤1

def factorArgs:List Assignment:=[.literal 184099 0,.add 0 184000 184099,.add 1 184001 184099,.add 15 184010 184099]
def namedFactor:=sequenceProgram (program factorArgs) prepareGroupFactor

theorem factor_named_source (s:MachineState) (pc:s.pc=0) {n k ptr:ℕ}
    (dim:s.indices 184000=n) (width:s.indices 184001=k) (src:s.indices 184010=ptr) (span:ptr+2*(n*k)≤s.indices 31):
    ∃ t f,execute namedFactor t s=some f ∧ Halted namedFactor f ∧ t≤2200*(n+1)*(k+1)^2+5 ∧
      ThinFactor (rawMatrix s.memory ptr n k) (f.indices 132853) (f.indices 132854) (f.indices 132780) f ∧
      s.indices 31≤f.indices 31 ∧ (∀ z,z<s.indices 31 → f.memory z=s.memory z) ∧
      (∀ i : ℕ, 184000 ≤ i → i ≠ 184099 → f.indices i=s.indices i):=by
  let a:=run factorArgs s
  let a0:MachineState:={a with pc:=0}
  have data:a0.indices 0=n ∧ a0.indices 1=k ∧ a0.indices 15=ptr ∧ a0.indices 31=s.indices 31:=by
    simp [a0,a,factorArgs,run,applyAssignment,destination,value,Function.update,dim,width,src]
  obtain ⟨n0,k0,p0,F0⟩:=data
  have mat:a0.memory=s.memory:=run_memory _ _
  obtain ⟨v,b,r,runB,haltB,time,small,_,rank,_,qspan,hspan,growth,low,fac,gram,bounds,norm⟩:=
    factor_ordinary_source a0 rfl (by rw [n0,k0,p0,F0];exact span)
  have go:=program_correct factorArgs s pc
  let f:=relocateState (program factorArgs).length b
  have cost:=time
  rw [n0,k0] at cost small fac
  rw [p0,mat] at fac
  rw [n0] at qspan gram bounds norm
  rw [k0] at hspan
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ go.1 go.2.1 runB,halted_sequence _ _ _ haltB,?_,?_,
    F0 ▸ growth,fun z hz=>(low z (F0 ▸ hz)).trans (congrFun mat z),?_⟩
  · change 4+1+v≤_;omega
  · change ThinFactor _ (b.indices 132853) _ _ f
    rw [rank];exact ⟨qspan,hspan,small,fac,gram,bounds,norm⟩
  · intro i hi notW
    have fr:=factor_keeps_permanent runB i hi
    apply fr.trans
    change (run factorArgs s).indices i=s.indices i
    apply run_index_outside;intro w hw;simp [factorArgs] at hw;rcases hw with rfl|rfl|rfl|rfl <;> simp [destination] <;> omega
end NLARootBatch.FactoredPerturbation
end
