module

public import SpectralRegularisation.Implementation.RootSeedIdentityWordsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedIdentityMachine
open DeterministicSpectralRegularisation

structure Output (s f : MachineState) : Prop where
  count : f.indices 0=s.indices 0
  base : f.indices 16=s.indices 16
  matrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) f.memory=1
  outside : NLARootSeedKrylovMachine.SpanFrame s f (s.indices 16) (s.indices 0*s.indices 0)
  indices : ∀i, 60600 ≤ i → f.indices i=s.indices i
  reals : ∀r, 10 ≤ r → f.registers r=s.registers r

theorem identity_clock_bound (N t : ℕ) (ht : t ≤ 4*N+10) :
    3+1+4+1+(6*(N*N)+4)+1+3+1+t+1+2+1 ≤ 6*N*N+4*N+32 :=by
  calc
    _ ≤ 3+1+4+1+(6*(N*N)+4)+1+3+1+(4*N+10)+1+2+1 :=by omega
    _=_ :=by ring

end NLARootSeedIdentityMachine
end
