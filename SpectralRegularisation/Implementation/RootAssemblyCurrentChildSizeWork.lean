module

public import SpectralRegularisation.Implementation.RootIndividualRoundClassifiedStretchWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open DeterministicSpectralRegularisation NLARootLocalStagePotential
/-- Both accelerated depths return the manuscript's exact integral child
exponents. The child is strictly smaller even for a positive rescan count. -/
theorem current_child_size {p:Parameters} {d:ℕ} (acc:accelerated p) (bounded:d≤paperM p.n p.depth):
    d<p.n ∧ (p.depth=0 → d^1000≤p.n^947) ∧ (p.depth=1 → d^50≤p.n^39):=by
  have gate:¬p.n<2^20:=not_lt.mpr acc.2
  have nn:1<p.n:=by have :=p.order;omega
  have zero (dep:p.depth=0):d^1000≤p.n^947:=by
    have upper:=bounded
    rw [paperM,if_neg gate,dep] at upper
    exact (pow_le_pow_left₀ (Nat.zero_le _) upper 1000).trans ((NLARootPhaseParameters.phaseM_zero_spec p.n p.order).2.2.1)
  have one (dep:p.depth=1):d^50≤p.n^39:=by
    have upper:=bounded
    rw [paperM,if_neg gate,dep] at upper
    exact (pow_le_pow_left₀ (Nat.zero_le _) upper 50).trans ((NLARootPhaseParameters.phaseM_one_spec p.n p.order).2.2.1)
  refine ⟨?_,zero,one⟩
  by_contra! hn
  rcases (show p.depth=0 ∨ p.depth=1 by have :=acc.1;omega) with eq|eq
  · exact (not_lt_of_ge ((pow_le_pow_left₀ (Nat.zero_le _) hn 1000).trans (zero eq))) (pow_lt_pow_right₀ nn (by decide))
  · exact (not_lt_of_ge ((pow_le_pow_left₀ (Nat.zero_le _) hn 50).trans (one eq))) (pow_lt_pow_right₀ nn (by decide))
end NLARootIndividualReference
end
