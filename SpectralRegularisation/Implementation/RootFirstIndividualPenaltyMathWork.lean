module

public import SpectralRegularisation.Implementation.RootFirstIndividualPenaltyDataWork

@[expose] public section

/-! Concrete instruction counts, halt target and advertised quadratic bound. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPenalty
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

theorem assignment_lengths : prepareAssignments.length=12 ∧ restoreAssignments.length=9 := by decide

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted program s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,program,hp,size] using h

theorem clock_bound (n : ℕ) : clock n ≤ 110*(n+1)^2 := by
  dsimp only [clock]
  nlinarith only [Nat.zero_le n,Nat.zero_le (n*n)]

end NLARootFirstIndividualPenalty
end
