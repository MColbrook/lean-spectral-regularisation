module

public import SpectralRegularisation.Implementation.RootSeedAllocatedTransferWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedAllocatedMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

structure Output (q R : ℕ) (s f : MachineState)
    (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))) : Prop where
  characteristic : NLARootSeedCharacteristicMachine.Output q R
    {run allocatorAssignments s with pc:=0} f pairs
  indices : ∀k, 65300 ≤ k → f.indices k=s.indices k
  reals : ∀k, 89 ≤ k → f.registers k=s.registers k

theorem allocated_clock_bound (n t : ℕ) (C : ℝ)
    (ht : (t:ℝ) ≤ (C+1000)*((n+1:ℕ):ℝ)^(3:ℕ)) :
    ((13+1+t+1:ℕ):ℝ) ≤ (C+1100)*((n+1:ℕ):ℝ)^(3:ℕ) :=by
  have hpNat : 0 < (n+1)^3:=pow_pos (by omega) 3
  have hp : (1:ℝ) ≤ ((n+1:ℕ):ℝ)^(3:ℕ) :=by
    exact_mod_cast (show 1 ≤ (n+1)^3 by omega)
  have hTime : 13+1+t+1=t+15:=by omega
  rw [hTime,Nat.cast_add]
  calc
    _ ≤ (C+1000)*((n+1:ℕ):ℝ)^(3:ℕ)+100*((n+1:ℕ):ℝ)^(3:ℕ) :=by
      exact add_le_add ht (by exact_mod_cast (show 15 ≤ 100*(n+1)^3 by omega))
    _=(C+1100)*((n+1:ℕ):ℝ)^(3:ℕ) :=by ring

end NLARootSeedAllocatedMachine
end
