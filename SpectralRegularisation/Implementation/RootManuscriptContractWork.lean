module

public import SpectralRegularisation

@[expose] public section

/-! Exact missing definitions from the canonical manuscript Challenge preface.
Copyright (c)2026 Matthew J.Colbrook, Apache2.0; see LICENSE. Existing accepted
CMatrix/condition-number/gap definitions are reused with zero repeated credit.
Only source definitions are copied; no Challenge import or proof hole is used.
The extraction binding records exact source fragments, lines and norm scope.
-/
noncomputable section
namespace DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator
structure Output (n : ℕ) where
  perturbation : CMatrix n
  eigenvalues : Fin n → ℂ
  eigenbasis : CMatrix n
  inverseEigenbasis : CMatrix n

noncomputable def CorrectOutput {n : ℕ} (A : CMatrix n) (δ C : ℝ)
    (o : Output n) : Prop :=
  ‖o.perturbation‖ < δ ∧
  Function.Injective o.eigenvalues ∧
  o.eigenbasis * o.inverseEigenbasis = 1 ∧
  o.inverseEigenbasis * o.eigenbasis = 1 ∧
  A + o.perturbation =
    o.eigenbasis * Matrix.diagonal o.eigenvalues * o.inverseEigenbasis ∧
  0 < spectralGap (A + o.perturbation) ∧
  eigenbasisConditionNumber (A + o.perturbation) /
    spectralGap (A + o.perturbation) ≤ C * Real.rpow ((n : ℝ) / δ) (20 / 3 : ℝ)

noncomputable def initialState (n : ℕ) (A : CMatrix n) (δ : ℝ) : MachineState where
  pc := 0
  registers := fun _ => 0
  indices := fun i => if i = 0 then n else 0
  memory := fun k =>
    if k = 0 then n else if k = 1 then δ else
      ∑ i : Fin n, ∑ j : Fin n,
        if k = 2 + 2 * (i.val * n + j.val) then (A i j).re
        else if k = 3 + 2 * (i.val * n + j.val) then (A i j).im else 0

def readComplex (m : ℕ → ℝ) (offset index : ℕ) : ℂ :=
  ⟨m (offset + 2 * index), m (offset + 2 * index + 1)⟩

def decodeOutput (n : ℕ) (m : ℕ → ℝ) : Output n where
  perturbation := fun i j => readComplex m 0 (i.val * n + j.val)
  eigenvalues := fun i => readComplex m (2 * n * n) i.val
  eigenbasis := fun i j => readComplex m (2 * n * n + 2 * n) (i.val * n + j.val)
  inverseEigenbasis := fun i j => readComplex m (4 * n * n + 2 * n) (i.val * n + j.val)

end DeterministicSpectralRegularisation
end
