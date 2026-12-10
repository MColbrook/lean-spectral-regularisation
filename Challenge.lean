/- Independent statement of Theorem 1.1 for Lean Comparator. -/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

namespace DeterministicSpectralRegularisation

open scoped Matrix.Norms.L2Operator

/-- Complex square matrices with exactly the Euclidean induced operator norm. -/
abbrev CMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Infimum of the products of the operator norms of an eigenbasis and its inverse over all
diagonalisations. The main theorem provides an invertible diagonalisation with distinct
eigenvalues, so the set defining this infimum is nonempty in the theorem. -/
noncomputable def eigenbasisConditionNumber {n : ℕ} (B : CMatrix n) : ℝ :=
  sInf {c : ℝ | ∃ (X W : CMatrix n) (eigenvals : Fin n → ℂ),
    X * W = 1 ∧ W * X = 1 ∧ B = X * Matrix.diagonal eigenvals * W ∧ c = ‖X‖ * ‖W‖}

/-- Minimum distance between different eigenvalues, written as a real infimum.
It is used in the main theorem only when n ≥ 2 and the returned spectrum is simple. -/
noncomputable def spectralGap {n : ℕ} (B : CMatrix n) : ℝ :=
  sInf {r : ℝ | ∃ (eigenvals μ : ℂ), eigenvals ≠ μ ∧ B.charpoly.IsRoot eigenvals ∧
    B.charpoly.IsRoot μ ∧ r = ‖eigenvals - μ‖}

/-- All mathematical outputs requested by Theorem 1.1. -/
structure Output (n : ℕ) where
  perturbation : CMatrix n
  eigenvalues : Fin n → ℂ
  eigenbasis : CMatrix n
  inverseEigenbasis : CMatrix n

/-- Strict perturbation radius, simple spectrum, both inverse identities, exact diagonalisation
and the uniform exponent 20/3. Gap positivity makes the division in the estimate valid. -/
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

/-! An exact real-field RAM with rational literals and natural indices. Its instruction set
has no root, floor, logarithm or subroutine oracle. Each successful transition costs one
tick, including memory and index work. The companion operation-count theorem represents index
words exactly in the field and bounds field operations and comparisons by twice the number
of ticks on the same run. -/

/-- An exact RAM instruction with fixed successors and branch targets. -/
inductive Instruction where
  | literal (dst : ℕ) (q : ℚ) (next : ℕ)
  | copy (dst src next : ℕ)
  | add (dst left right next : ℕ)
  | sub (dst left right next : ℕ)
  | mul (dst left right next : ℕ)
  | div (dst numerator denominator next : ℕ)
  | branchLT (left right yes no : ℕ)
  | branchEQ (left right yes no : ℕ)
  | read (dst addressRegister next : ℕ)
  | write (addressRegister src next : ℕ)
  | indexLiteral (dst value next : ℕ)
  | indexAdd (dst left right next : ℕ)
  | indexSub (dst left right next : ℕ)
  | indexMul (dst left right next : ℕ)
  | indexBranchLT (left right yes no : ℕ)
  | indexToReal (dst src next : ℕ)
  | halt
  deriving DecidableEq

/-- The program counter, real and index registers, and real memory at natural addresses. -/
structure MachineState where
  pc : ℕ
  registers : ℕ → ℝ
  indices : ℕ → ℕ
  memory : ℕ → ℝ

/-- A finite list of instructions, indexed from zero by the program counter. -/
abbrev Program := List Instruction

/-- One transition, undefined at halt, on an invalid instruction address or at division by zero. -/
noncomputable def step (p : Program) (s : MachineState) : Option MachineState := by
  classical
  exact do
    let instruction ← p[s.pc]?
    match instruction with
    | .literal d q j => some { s with pc := j, registers := Function.update s.registers d (q : ℝ) }
    | .copy d a j => some { s with pc := j, registers := Function.update s.registers d (s.registers a) }
    | .add d a b j => some { s with pc := j, registers := Function.update s.registers d (s.registers a + s.registers b) }
    | .sub d a b j => some { s with pc := j, registers := Function.update s.registers d (s.registers a - s.registers b) }
    | .mul d a b j => some { s with pc := j, registers := Function.update s.registers d (s.registers a * s.registers b) }
    | .div d a b j => if s.registers b = 0 then none else some { s with pc := j, registers := Function.update s.registers d (s.registers a / s.registers b) }
    | .branchLT a b j k => some { s with pc := if s.registers a < s.registers b then j else k }
    | .branchEQ a b j k => some { s with pc := if s.registers a = s.registers b then j else k }
    | .read d a j => some { s with pc := j, registers := Function.update s.registers d (s.memory (s.indices a)) }
    | .write a v j => some { s with pc := j, memory := Function.update s.memory (s.indices a) (s.registers v) }
    | .indexLiteral d v j => some { s with pc := j, indices := Function.update s.indices d v }
    | .indexAdd d a b j => some { s with pc := j, indices := Function.update s.indices d (s.indices a + s.indices b) }
    | .indexSub d a b j => some { s with pc := j, indices := Function.update s.indices d (s.indices a - s.indices b) }
    | .indexMul d a b j => some { s with pc := j, indices := Function.update s.indices d (s.indices a * s.indices b) }
    | .indexBranchLT a b j k => some { s with pc := if s.indices a < s.indices b then j else k }
    | .indexToReal d a j => some { s with pc := j, registers := Function.update s.registers d (s.indices a : ℝ) }
    | .halt => none

/-- Exactly t valid deterministic steps. A zero division or invalid program
counter cannot occur along an execution yielding a final state. -/
noncomputable def execute (p : Program) : ℕ → MachineState → Option MachineState
  | 0, s => some s
  | t + 1, s => (step p s).bind (execute p t)

/-- The current program counter points to the halt instruction. -/
def Halted (p : Program) (s : MachineState) : Prop := p[s.pc]? = some .halt

/-- Input layout: n, δ, then real and imaginary parts of A in row-major order.
All other memory cells and registers start at zero; index register zero holds n. -/
noncomputable def initialState (n : ℕ) (A : CMatrix n) (δ : ℝ) : MachineState where
  pc := 0
  registers := fun _ => 0
  indices := fun i => if i = 0 then n else 0
  memory := fun k =>
    if k = 0 then n else if k = 1 then δ else
      ∑ i : Fin n, ∑ j : Fin n,
        if k = 2 + 2 * (i.val * n + j.val) then (A i j).re
        else if k = 3 + 2 * (i.val * n + j.val) then (A i j).im else 0

/-- Read a complex array element from its adjacent real and imaginary memory words. -/
def readComplex (m : ℕ → ℝ) (offset index : ℕ) : ℂ :=
  ⟨m (offset + 2 * index), m (offset + 2 * index + 1)⟩

/-- Output memory: E, eigenvals, X, W, each stored as real/imaginary pairs. -/
def decodeOutput (n : ℕ) (m : ℕ → ℝ) : Output n where
  perturbation := fun i j => readComplex m 0 (i.val * n + j.val)
  eigenvalues := fun i => readComplex m (2 * n * n) i.val
  eigenbasis := fun i j => readComplex m (2 * n * n + 2 * n) (i.val * n + j.val)
  inverseEigenbasis := fun i j => readComplex m (4 * n * n + 2 * n) (i.val * n + j.val)

/-- One deterministic program covers all admissible inputs, including defective matrices,
with strict perturbation radius and a uniform work bound. See `Solution` for the proof. -/
theorem theorem_1_1 :
    ∃ (p : Program) (C K : ℝ) (d : ℕ), 0 < C ∧ 0 < K ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (A : CMatrix n), ‖A‖ ≤ 1 →
        ∀ (δ : ℝ), 0 < δ → δ < 1 / 2 →
          ∃ (t : ℕ) (s : MachineState),
            execute p t (initialState n A δ) = some s ∧ Halted p s ∧
            CorrectOutput A δ C (decodeOutput n s.memory) ∧
            (t : ℝ) ≤ K * (n : ℝ) ^ 3 * (Real.log ((n : ℝ) / δ)) ^ d := by
  sorry

end DeterministicSpectralRegularisation
