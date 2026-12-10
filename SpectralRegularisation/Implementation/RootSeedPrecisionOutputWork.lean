module

public import SpectralRegularisation.Implementation.RootSeedPrecisionSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrecisionMachine
open DeterministicSpectralRegularisation

structure Output (s f : MachineState) : Prop where
  count : f.indices 0=s.indices 0
  bits : f.indices 18=Nat.clog 2 (targetQ (s.indices 0))
  power : f.indices 103=2^(f.indices 18)
  covers : targetQ (s.indices 0) ≤ 2^(f.indices 18)
  minimal : ∀k, targetQ (s.indices 0) ≤ 2^k → f.indices 18 ≤ k
  target : f.indices 105=targetQ (s.indices 0)
  memory : f.memory=s.memory
  reals : f.registers=s.registers
  indices : ∀i, 108 ≤ i → f.indices i=s.indices i

end NLARootSeedPrecisionMachine
end
