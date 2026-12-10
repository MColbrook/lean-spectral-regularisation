module

public import SpectralRegularisation.Implementation.RootOldPoleStrongFactsWork
public import SpectralRegularisation.Implementation.RootSeedOriginalLogWork

@[expose] public section

/-! Literal-input forms of the already executed strong seed certificate.
The actual seed comparison counter supplies its logarithmic level bound.
No level, matrix, gap, norm or successful trace is assumed afresh. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralInitialFacts
open DeterministicSpectralRegularisation NLARootSeedLiteralPrefix
  NLARootOldPoleSeedFacts NLARootSeedOriginalLog NLARootGlobalExponentBudget
open scoped Matrix.Norms.L2Operator

theorem literal_seed_facts (n : ℕ) (A : CMatrix n) (delta : ℝ) (seed final : MachineState)
    (h : NLARootSeedNormalizedStrong.Certificate (literalInput n A delta) seed final)
    (hn : 2 ≤ n) (hd : 0 < delta) (hu : delta < 1/2) (hA : ‖A‖ ≤ 1) :
    SeedFacts n final A
      (NLASeedOriginalCompleteCertificate.physicalMatrix (literalInput n A delta) seed 91084)
      (NLASeedOriginalCompleteCertificate.physicalMatrix (literalInput n A delta) seed 91085) := by
  have fields:=literal_input_fields n A delta
  have hRaw : ‖NLARootSeedInitializedMachine.inputMatrix (literalInput n A delta)‖ ≤ 1 := by
    rw [literal_input_matrix]
    exact hA
  have f:=NLARootOldPoleStrongFacts.strong_seed_facts h
    (by simpa only [fields.2.1] using hn)
    (by simpa only [fields.2.2.2.1] using hd)
    (by simpa only [fields.2.2.2.1] using hu) hRaw
  rw [literal_input_matrix] at f
  exact f

theorem literal_level_bound (n : ℕ) (A : CMatrix n) (delta : ℝ) (seed final : MachineState)
    (h : NLARootSeedNormalizedStrong.Certificate (literalInput n A delta) seed final)
    (hn : 2 ≤ n) (hd : 0 < delta) (hu : delta ≤ 1) :
    (final.indices 91010:ℝ) ≤ logBudget ((n:ℝ)/delta) := by
  have fields:=literal_input_fields n A delta
  rw [h.normalized.original.level]
  have hCount:=actual_countLevel_le (literalInput n A delta)
    (by simpa only [fields.2.1] using hn)
    (by simpa only [fields.2.2.2.1] using hd)
    (by simpa only [fields.2.2.2.1] using hu)
  simpa only [fields.2.1,fields.2.2.2.1] using hCount

end NLARootLiteralInitialFacts
end
