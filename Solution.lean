module

public import SpectralRegularisation.Implementation.RootTheoremOneOneCompleteWork

@[expose] public section
namespace DeterministicSpectralRegularisation

open scoped Matrix.Norms.L2Operator

/-- A fixed deterministic program regularises every admissible complex matrix
within the prescribed perturbation radius and the uniform cubic polylogarithmic
work bound. The output and spectral estimate are specified by `CorrectOutput`. -/
theorem theorem_1_1 :
    ∃ (p : Program) (C K : ℝ) (d : ℕ), 0 < C ∧ 0 < K ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (A : CMatrix n), ‖A‖ ≤ 1 →
        ∀ (δ : ℝ), 0 < δ → δ < 1 / 2 →
          ∃ (t : ℕ) (s : MachineState),
            execute p t (initialState n A δ) = some s ∧ Halted p s ∧
            CorrectOutput A δ C (decodeOutput n s.memory) ∧
            (t : ℝ) ≤ K * (n : ℝ) ^ 3 * (Real.log ((n : ℝ) / δ)) ^ d :=
  NLARootBatch.MixedReference.complete_theorem_one_one

end DeterministicSpectralRegularisation
