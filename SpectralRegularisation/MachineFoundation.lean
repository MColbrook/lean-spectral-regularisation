/-
Copyright (c) 2026 Matthew J. Colbrook.
Released under Apache 2.0 license; see LICENSE.
AI-assisted development by OpenAI Codex. See formalization.yaml.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public import Mathlib.Data.Nat.Digits.Defs

public import Mathlib.Basic.Real.Basic

public import Mathlib.Algebra.BigOperators.Fin

public import Mathlib.Tactic.Positivity

public import Mathlib.Tactic.Zify

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

public import Mathlib.Order.ConditionallyCompleteLattice.Finset

public import Mathlib.FieldTheory.Separable

public import Mathlib.Analysis.InnerProductSpace.LinearMap

public import Ray.Koebe.Koebe

public import Mathlib.Analysis.Complex.Basic

public import Mathlib.Tactic.Linarith

public import Mathlib.Tactic.LinearCombination

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Analytic.Polynomial

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

public import Mathlib.MeasureTheory.Integral.Layercake

public import Mathlib.Analysis.Complex.AbsMax

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

public import Ray.Dynamics.Multiple

public import Mathlib.RingTheory.Polynomial.Resultant.Basic

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.ClosureSwap

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Meromorphic.Order

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Topology.LocalAtTarget

public import Mathlib.Analysis.Analytic.Uniqueness

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Connected.LocallyConnected

public import Mathlib.Topology.Homotopy.Lifting

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Tactic.FunProp

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Tactic.FieldSimp

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.UnitInterval

public import Mathlib.Analysis.Convex.Basic

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.GroupTheory.Perm.Fin

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.Set.Finite.Basic

public import Mathlib.Topology.Covering.FundamentalGroupCircle

public import Mathlib.Analysis.Convex.Star

public import Mathlib.Topology.Connected.TotallyDisconnected

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.GroupTheory.GroupAction.Basic

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.Path

public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Complex.CauchyIntegral

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic

public import Mathlib.Algebra.Polynomial.Roots

public import Mathlib.Topology.Constructions

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.Push

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Trace

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.MeanValue

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Polynomial.GaussLucas

public import Mathlib.Algebra.Order.Floor.Semiring

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.NoncommRing

public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Topology.Instances.Matrix

public import Mathlib.Data.Fintype.Perm

public import Mathlib.Tactic.GCongr

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Polynomial.BigOperators

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.Basis

public import Mathlib.Analysis.InnerProductSpace.PiL2

public import Mathlib.Algebra.Polynomial.Expand

public import Mathlib.Logic.Equiv.Basic

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

public import Mathlib.Analysis.Normed.Group.Constructions

public import Mathlib.Topology.Order.IntermediateValue

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Basic.Complex.Basic

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Nat.Log

public import OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Arithmetic.RankBound
public import OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Arithmetic.FieldExtension

@[expose] public section

namespace DeterministicSpectralRegularisation

open scoped Matrix.Norms.L2Operator
abbrev CMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def eigenbasisConditionNumber {n : ℕ} (B : CMatrix n) : ℝ :=
  sInf {c : ℝ | ∃ (X W : CMatrix n) (eigenvals : Fin n → ℂ),
    X * W = 1 ∧ W * X = 1 ∧ B = X * Matrix.diagonal eigenvals * W ∧ c = ‖X‖ * ‖W‖}

theorem correction_exact {n : ℕ} (B X Z W : CMatrix n) (hWX : W * X = 1) :
    (B + (X * Z - B * X) * W) * X = X * Z := by
  rw [Matrix.add_mul, Matrix.mul_assoc, hWX, Matrix.mul_one]
  simpa only [add_sub_assoc] using add_sub_cancel_left (B * X) (X * Z)

theorem correction_similarity {n : ℕ} (B X Z W : CMatrix n) (hXW : X * W = 1) :
    B + (X * Z - B * X) * W = X * Z * W := by
  rw [Matrix.sub_mul, Matrix.mul_assoc B X W, hXW, Matrix.mul_one]
  simpa only [add_sub_assoc] using add_sub_cancel_left B (X * Z * W)

theorem correction_norm_bound {n : ℕ} (B X Z W : CMatrix n) (ε M : ℝ)
    (hε : 0 ≤ ε) (hresidual : ‖X * Z - B * X‖ ≤ ε) (hinverse : ‖W‖ ≤ M) :
    ‖(X * Z - B * X) * W‖ ≤ ε * M := by
  exact (norm_mul_le _ _).trans (mul_le_mul hresidual hinverse (norm_nonneg _) hε)

theorem parameter_arithmetic :
    (545 / 576 : ℚ) < 947 / 1000 ∧
    (5 - 947 / 1000 : ℚ) / 2 = 4053 / 2000 ∧
    (947 / 1000 : ℚ) * ((5 - 39 / 50) / 2) = 199817 / 100000 ∧
    (3 / 2 : ℚ) * (947 / 1000) * (39 / 50) = 110799 / 100000 ∧
    (4053 / 2000 + 199817 / 100000 + 110799 / 100000 : ℚ) = 256633 / 50000 ∧
    (256633 / 50000 + 3053 / 2000 : ℚ) = 166479 / 25000 ∧
    (20 / 3 - 166479 / 25000 : ℚ) = 563 / 75000 ∧
    (0 : ℚ) < 563 / 75000 ∧
    (947 / 1000 : ℚ) * (3 + 545 / 576 - 39 / 50) = 43176571 / 14400000 ∧
    (43176571 / 14400000 : ℚ) < 3 ∧
    (4 : ℚ) * (947 / 1000) * (39 / 50) = 36933 / 12500 ∧
    (36933 / 12500 : ℚ) < 3 ∧
    (2 - 23 / 192 + (19 / 50) * (25 / 144) : ℚ) = 1 + 545 / 576 ∧
    (1 + 2 * (25 / 144) + 5 * (23 / 192) : ℚ) = 1 + 545 / 576 ∧
    (2 + 23 / 192 - 25 / 144 : ℚ) = 1 + 545 / 576 ∧
    (25 * (1 / 4 + 1024) : ℚ) < 2 ^ 15 ∧
    (1 / 3 + (102 / 100) * (1 / 32 + 1 / 1024) : ℚ) < 1 := by
  norm_num

theorem weighted_phase_margin :
    (9 / 10 : ℝ) < (977 / 1000 : ℝ) * (99 / 101) * Real.exp (-(1 / 25 : ℝ)) := by
  have he : (24 / 25 : ℝ) ≤ Real.exp (-(1 / 25 : ℝ)) := by
    convert Real.add_one_le_exp (-(1 / 25 : ℝ)) using 1 <;> norm_num
  have hcoeff : (0 : ℝ) ≤ (977 / 1000 : ℝ) * (99 / 101) := by norm_num
  calc
    (9 / 10 : ℝ) < (977 / 1000 : ℝ) * (99 / 101) * (24 / 25) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left he hcoeff

theorem inverse_gap_from_projector_bound (projectorNorm gap Q : ℝ)
    (hgap : 0 < gap) (hprojector : 1 ≤ projectorNorm)
    (hcutoff : projectorNorm / gap ≤ Q) : 1 / gap ≤ Q := by
  exact (div_le_div_of_nonneg_right hprojector (le_of_lt hgap)).trans hcutoff

theorem conditionNumber_le_given_basis {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) :
    eigenbasisConditionNumber B ≤ ‖X‖ * ‖W‖ := by
  unfold eigenbasisConditionNumber
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨X', W', eigenvals', _, _, _, rfl⟩
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · exact ⟨X, W, eigenvals, hXW, hWX, hB, rfl⟩

theorem log_cube_bound (R θ : ℝ) (hR : 1 ≤ R) (hθ : 0 < θ) :
    (7 + Real.log R / Real.log 2) ^ 3 ≤
      (7 + 1 / (θ / 3) / Real.log 2) ^ 3 * R ^ θ := by
  have hR0 : 0 ≤ R := le_trans (by norm_num) hR
  have hq : 0 < θ / 3 := div_pos hθ (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : 1 ≤ R ^ (θ / 3) := Real.one_le_rpow hR (le_of_lt hq)
  have hlog : Real.log R ≤ R ^ (θ / 3) / (θ / 3) := Real.log_le_rpow_div hR0 hq
  have hseven : (7 : ℝ) ≤ 7 * R ^ (θ / 3) := by
    simpa using mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 7 by norm_num)
  have hbase : 7 + Real.log R / Real.log 2 ≤
      (7 + 1 / (θ / 3) / Real.log 2) * R ^ (θ / 3) := by
    calc
      7 + Real.log R / Real.log 2 ≤
          7 * R ^ (θ / 3) + (R ^ (θ / 3) / (θ / 3)) / Real.log 2 :=
        add_le_add hseven (div_le_div_of_nonneg_right hlog (le_of_lt hlog2))
      _ = _ := by ring
  have hbase0 : 0 ≤ 7 + Real.log R / Real.log 2 :=
    add_nonneg (by norm_num) (div_nonneg (Real.log_nonneg hR) (le_of_lt hlog2))
  have hpower : (R ^ (θ / 3)) ^ 3 = R ^ θ := by
    rw [← Real.rpow_mul_natCast hR0]
    congr 1
    ring
  calc
    (7 + Real.log R / Real.log 2) ^ 3 ≤
        ((7 + 1 / (θ / 3) / Real.log 2) * R ^ (θ / 3)) ^ 3 :=
      pow_le_pow_left₀ hbase0 hbase 3
    _ = (7 + 1 / (θ / 3) / Real.log 2) ^ 3 * R ^ θ := by rw [mul_pow, hpower]

/-! Integer-packing development (source Lemma 6.1). -/

open scoped BigOperators

def radixEncode (D : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | a + 1, d => d 0 + D * radixEncode D a (fun i => d (i + 1))

theorem radixEncode_eq_sum (D a : ℕ) (d : ℕ → ℕ) :
    radixEncode D a d = ∑ i ∈ Finset.range a, d i * D ^ i := by
  induction a generalizing d with
  | zero => simp [radixEncode]
  | succ a ih =>
    rw [radixEncode, ih, Finset.sum_range_succ']
    simp only [pow_succ, pow_zero, mul_one]
    rw [Finset.mul_sum]
    conv_rhs => rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring

theorem radixEncode_div (D a : ℕ) (d : ℕ → ℕ) (hD : 0 < D)
    (hd : d 0 < D) :
    radixEncode D (a + 1) d / D = radixEncode D a (fun i => d (i + 1)) := by
  simp only [radixEncode]
  rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hd, zero_add]

theorem radixEncode_digit (D a : ℕ) (d : ℕ → ℕ) (hD : 0 < D)
    (hd : ∀ i < a, d i < D) (i : ℕ) (hi : i < a) :
    radixEncode D a d / D ^ i % D = d i := by
  induction i generalizing a d with
  | zero =>
    cases a with
    | zero => omega
    | succ a =>
      simp [radixEncode, Nat.add_mod, Nat.mod_eq_of_lt (hd 0 (by omega))]
  | succ i ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, radixEncode_div D a d hD (hd 0 (by omega))]
      exact ih a (fun j => d (j + 1)) (fun j hj => hd (j + 1) (by omega)) (by omega)

theorem radixEncode_lt (D a : ℕ) (d : ℕ → ℕ) (_hD : 0 < D)
    (hd : ∀ i < a, d i < D) : radixEncode D a d < D ^ a := by
  induction a generalizing d with
  | zero => simp [radixEncode]
  | succ a ih =>
    have h := ih (fun i => d (i + 1)) (fun i hi => hd (i + 1) (by omega))
    have h0 := hd 0 (by omega)
    simp only [radixEncode, pow_succ']
    nlinarith

def biasedDigit (b : ℕ) (H : ℤ) (M : ℕ → ℕ → ℤ) (v : ℕ → ℤ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range b, (M i j + H).toNat * (v j + H).toNat

def packedColumn (D a : ℕ) (H : ℤ) (M : ℕ → ℕ → ℤ) (j : ℕ) : ℕ :=
  radixEncode D a (fun i => (M i j + H).toNat)

def packedProduct (D a b : ℕ) (H : ℤ) (M : ℕ → ℕ → ℤ) (v : ℕ → ℤ) : ℕ :=
  ∑ j ∈ Finset.range b, packedColumn D a H M j * (v j + H).toNat

theorem packedProduct_eq_radixEncode (D a b : ℕ) (H : ℤ)
    (M : ℕ → ℕ → ℤ) (v : ℕ → ℤ) :
    packedProduct D a b H M v = radixEncode D a (biasedDigit b H M v) := by
  simp only [packedProduct, packedColumn, radixEncode_eq_sum, biasedDigit,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem biasedDigit_bound (n a b D : ℕ) (H : ℤ) (hH : 1 ≤ H)
    (hb : b ≤ n) (hD : (4 * n : ℤ) * H ^ 2 < D)
    (M : ℕ → ℕ → ℤ) (v : ℕ → ℤ)
    (hM : ∀ i < a, ∀ j < b, -H ≤ M i j ∧ M i j ≤ H)
    (hv : ∀ j < b, -H ≤ v j ∧ v j ≤ H) (i : ℕ) (hi : i < a) :
    biasedDigit b H M v i < D := by
  have hterm : ∀ j ∈ Finset.range b,
      ((M i j + H).toNat * (v j + H).toNat : ℕ) ≤ (4 * H ^ 2).toNat := by
    intro j hj
    have hm := hM i hi j (Finset.mem_range.mp hj)
    have hvec := hv j (Finset.mem_range.mp hj)
    have hm0 : 0 ≤ M i j + H := by omega
    have hv0 : 0 ≤ v j + H := by omega
    zify
    rw [Int.toNat_of_nonneg hm0, Int.toNat_of_nonneg hv0,
      Int.toNat_of_nonneg (by positivity : (0 : ℤ) ≤ 4 * H ^ 2)]
    nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ H - M i j)
      (by omega : (0 : ℤ) ≤ v j + H),
      mul_nonneg (by omega : (0 : ℤ) ≤ H) (by omega : (0 : ℤ) ≤ H - v j)]
  have hsum : biasedDigit b H M v i ≤ b * (4 * H ^ 2).toNat := by
    simpa [biasedDigit] using Finset.sum_le_sum hterm
  have hbound : b * (4 * H ^ 2).toNat < D := by
    zify
    rw [Int.toNat_of_nonneg (by positivity : (0 : ℤ) ≤ 4 * H ^ 2)]
    have hbn : (b : ℤ) ≤ n := by exact_mod_cast hb
    nlinarith [mul_nonneg (sub_nonneg.mpr hbn) (sq_nonneg H)]
  exact hsum.trans_lt hbound

theorem packedProduct_digit (n a b D : ℕ) (H : ℤ) (hH : 1 ≤ H)
    (hb : b ≤ n) (hD : (4 * n : ℤ) * H ^ 2 < D)
    (M : ℕ → ℕ → ℤ) (v : ℕ → ℤ)
    (hM : ∀ i < a, ∀ j < b, -H ≤ M i j ∧ M i j ≤ H)
    (hv : ∀ j < b, -H ≤ v j ∧ v j ≤ H) (i : ℕ) (hi : i < a) :
    packedProduct D a b H M v / D ^ i % D = biasedDigit b H M v i := by
  rw [packedProduct_eq_radixEncode]
  apply radixEncode_digit D a _ _ (fun j hj => biasedDigit_bound n a b D H hH hb hD M v hM hv j hj) i hi
  have hnonneg : (0 : ℤ) ≤ (4 * n : ℤ) * H ^ 2 := by positivity
  exact_mod_cast lt_of_le_of_lt hnonneg hD

theorem packedProduct_unbias (a b : ℕ) (H : ℤ) (M : ℕ → ℕ → ℤ) (v : ℕ → ℤ)
    (hM : ∀ i < a, ∀ j < b, -H ≤ M i j)
    (hv : ∀ j < b, -H ≤ v j) (i : ℕ) (hi : i < a) :
    (biasedDigit b H M v i : ℤ) - H * (∑ j ∈ Finset.range b, M i j) -
      H * (∑ j ∈ Finset.range b, v j) - b * H ^ 2 =
      ∑ j ∈ Finset.range b, M i j * v j := by
  have hcast : (biasedDigit b H M v i : ℤ) =
      ∑ j ∈ Finset.range b, (M i j + H) * (v j + H) := by
    simp only [biasedDigit, Nat.cast_sum, Nat.cast_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Int.toNat_of_nonneg (by have := hM i hi j (Finset.mem_range.mp hj); omega),
      Int.toNat_of_nonneg (by have := hv j (Finset.mem_range.mp hj); omega)]
  rw [hcast]
  simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

/-- Descending binary search. `width` is halved once per step. The result is
the selected multiple of the final cell width, represented as a real field value.
There is no floor, root, logarithm, division of integers, or native evaluation. -/
noncomputable def dyadicSelect : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | k + 1, x, width =>
      let half := width / 2
      if x < half then dyadicSelect k x half
      else half + dyadicSelect k (x - half) half

theorem dyadicSelect_correct (k q : ℕ) (x w : ℝ) (hw : 0 < w)
    (hq : q < 2 ^ k) (hxlo : (q : ℝ) * w ≤ x)
    (hxhi : x < ((q : ℝ) + 1) * w) :
    dyadicSelect k x ((2 : ℝ) ^ k * w) = (q : ℝ) * w := by
  induction k generalizing q x with
  | zero =>
    have hq0 : q = 0 := by simpa using hq
    simp [hq0, dyadicSelect]
  | succ k ih =>
    have hhalf : (2 : ℝ) ^ (k + 1) * w / 2 = (2 : ℝ) ^ k * w := by
      rw [pow_succ]
      ring
    have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_cast
    simp only [dyadicSelect, hhalf]
    by_cases hqhalf : q < 2 ^ k
    · have hqle : (q : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
        rw [← hcast]
        exact_mod_cast hqhalf
      have hbranch : x < (2 : ℝ) ^ k * w :=
        hxhi.trans_le (mul_le_mul_of_nonneg_right hqle hw.le)
      rw [ite_eq_left hbranch]
      exact ih q x hqhalf hxlo hxhi
    · have hqle : 2 ^ k ≤ q := Nat.le_of_not_lt hqhalf
      have hbranch : ¬ x < (2 : ℝ) ^ k * w := by
        have hqr : (2 : ℝ) ^ k ≤ (q : ℝ) := by
          rw [← hcast]
          exact_mod_cast hqle
        exact not_lt.mpr ((mul_le_mul_of_nonneg_right hqr hw.le).trans hxlo)
      rw [ite_eq_right hbranch]
      have hqsub : q - 2 ^ k < 2 ^ k := by
        rw [pow_succ] at hq
        omega
      have hsubcast : ((q - 2 ^ k : ℕ) : ℝ) = (q : ℝ) - (2 : ℝ) ^ k := by
        rw [Nat.cast_sub hqle, hcast]
      rw [ih (q - 2 ^ k) (x - (2 : ℝ) ^ k * w) hqsub
        (by rw [hsubcast]; nlinarith)
        (by rw [hsubcast]; nlinarith), hsubcast]
      ring

/-- A field operation / comparison upper bound for the recursive search:
one division and one comparison per level, plus at most one subtraction and
one addition. This counts this recursion, not execution of the full main program. -/
noncomputable def dyadicSelectWork : ℕ → ℝ → ℝ → ℕ
  | 0, _, _ => 0
  | k + 1, x, width =>
      let half := width / 2
      if x < half then 2 + dyadicSelectWork k x half
      else 4 + dyadicSelectWork k (x - half) half

theorem dyadicSelectWork_le (k : ℕ) (x width : ℝ) :
    dyadicSelectWork k x width ≤ 4 * k := by
  induction k generalizing x width with
  | zero => simp [dyadicSelectWork]
  | succ k ih =>
    simp only [dyadicSelectWork]
    split
    · have := ih x (width / 2)
      omega
    · have := ih (x - width / 2) (width / 2)
      omega

theorem radixEncode_succ_high (D a : ℕ) (d : ℕ → ℕ) :
    radixEncode D (a + 1) d = radixEncode D a d + d a * D ^ a := by
  simp only [radixEncode_eq_sum, Finset.sum_range_succ]

/-- Recover digits from highest to lowest, retaining the usual low-to-high
array order in the result. `D` and the initial `width` are preprocessed values.
Each row uses three additional field operations beyond `dyadicSelect`. -/
noncomputable def dyadicUnpack (D : ℝ) (bits : ℕ) : ℕ → ℝ → ℝ → List ℝ
  | 0, _, _ => []
  | a + 1, x, width =>
      let place := width / D
      let selected := dyadicSelect bits x width
      dyadicUnpack D bits a (x - selected) place ++ [selected / place]

theorem dyadicUnpack_correct (bits a : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i < a, d i < 2 ^ bits) :
    dyadicUnpack (2 ^ bits : ℕ) bits a (radixEncode (2 ^ bits) a d)
      (((2 ^ bits : ℕ) : ℝ) ^ a) = (List.range a).map (fun i => (d i : ℝ)) := by
  induction a with
  | zero => simp [dyadicUnpack]
  | succ a ih =>
    have hD : 0 < (2 ^ bits : ℕ) := by positivity
    have hDr : (0 : ℝ) < ((2 ^ bits : ℕ) : ℝ) := by exact_mod_cast hD
    have hplace : (0 : ℝ) < ((2 ^ bits : ℕ) : ℝ) ^ a := pow_pos hDr a
    have hdiv : (((2 ^ bits : ℕ) : ℝ) ^ (a + 1)) / (2 ^ bits : ℕ) =
        ((2 ^ bits : ℕ) : ℝ) ^ a := by
      rw [pow_succ, mul_div_cancel_right₀ _ (ne_of_gt hDr)]
    have hlow := radixEncode_lt (2 ^ bits) a d hD (fun i hi => hd i (by omega))
    have hhigh : (radixEncode (2 ^ bits) (a + 1) d : ℝ) =
        (radixEncode (2 ^ bits) a d : ℝ) + (d a : ℝ) * ((2 ^ bits : ℕ) : ℝ) ^ a := by
      rw [radixEncode_succ_high]
      push_cast
      rfl
    have hlowr : (radixEncode (2 ^ bits) a d : ℝ) < ((2 ^ bits : ℕ) : ℝ) ^ a := by
      exact_mod_cast hlow
    have hselect : dyadicSelect bits (radixEncode (2 ^ bits) (a + 1) d)
        (((2 ^ bits : ℕ) : ℝ) ^ (a + 1)) =
        (d a : ℝ) * ((2 ^ bits : ℕ) : ℝ) ^ a := by
      have hw : ((2 ^ bits : ℕ) : ℝ) ^ (a + 1) =
          (2 : ℝ) ^ bits * ((2 ^ bits : ℕ) : ℝ) ^ a := by
        rw [pow_succ']
        norm_cast
      rw [hw]
      apply dyadicSelect_correct bits (d a) _ _ hplace (hd a (by omega))
      · rw [hhigh]
        exact le_add_of_nonneg_left (Nat.cast_nonneg _)
      · rw [hhigh]
        nlinarith
    simp only [dyadicUnpack, hdiv, hselect]
    have hrest : (radixEncode (2 ^ bits) (a + 1) d : ℝ) -
        (d a : ℝ) * ((2 ^ bits : ℕ) : ℝ) ^ a = (radixEncode (2 ^ bits) a d : ℝ) := by
      rw [hhigh]
      ring
    rw [hrest, mul_div_cancel_right₀ _ (ne_of_gt hplace),
      ih (fun i hi => hd i (by omega))]
    simp [List.range_succ, List.map_append]

noncomputable def dyadicUnpackWork (D : ℝ) (bits : ℕ) : ℕ → ℝ → ℝ → ℕ
  | 0, _, _ => 0
  | a + 1, x, width =>
      let place := width / D
      let selected := dyadicSelect bits x width
      3 + dyadicSelectWork bits x width +
        dyadicUnpackWork D bits a (x - selected) place

theorem dyadicUnpackWork_le (D : ℝ) (bits a : ℕ) (x width : ℝ) :
    dyadicUnpackWork D bits a x width ≤ a * (4 * bits + 3) := by
  induction a generalizing x width with
  | zero => simp [dyadicUnpackWork]
  | succ a ih =>
    simp only [dyadicUnpackWork]
    have hselect := dyadicSelectWork_le bits x width
    have hrest := ih (x - dyadicSelect bits x width) (width / D)
    nlinarith

structure PackedMatrixData where
  radix : ℝ
  width : ℝ
  bound : ℝ
  columns : ℕ → ℝ
  rowBias : ℕ → ℝ

/-- A decoder with constant-time cons at each row, in descending row order.
One final reversal gives the usual order without repeated list append. -/
noncomputable def dyadicUnpackDescending (D : ℝ) (bits : ℕ) : ℕ → ℝ → ℝ → List ℝ
  | 0, _, _ => []
  | a + 1, x, width =>
      let place := width / D
      let selected := dyadicSelect bits x width
      (selected / place) :: dyadicUnpackDescending D bits a (x - selected) place

theorem dyadicUnpackDescending_eq_reverse (D : ℝ) (bits a : ℕ) (x width : ℝ) :
    dyadicUnpackDescending D bits a x width = (dyadicUnpack D bits a x width).reverse := by
  induction a generalizing x width with
  | zero => simp [dyadicUnpackDescending, dyadicUnpack]
  | succ a ih => simp [dyadicUnpackDescending, dyadicUnpack, ih]

noncomputable def dyadicUnpackFast (D : ℝ) (bits a : ℕ) (x width : ℝ) : List ℝ :=
  (dyadicUnpackDescending D bits a x width).reverse

theorem dyadicUnpackFast_eq (D : ℝ) (bits a : ℕ) (x width : ℝ) :
    dyadicUnpackFast D bits a x width = dyadicUnpack D bits a x width := by
  rw [dyadicUnpackFast, dyadicUnpackDescending_eq_reverse, List.reverse_reverse]

/-- The preprocessed field values. The finite sums are preprocessing, not part
of a subsequent query. Powers of the common radix can be shared by all columns. -/
noncomputable def preparePackedMatrix (bits a b : ℕ) (H : ℤ) (M : ℕ → ℕ → ℤ) : PackedMatrixData where
  radix := (2 ^ bits : ℕ)
  width := ((2 ^ bits : ℕ) : ℝ) ^ a
  bound := H
  columns := fun j => ∑ i ∈ Finset.range a,
    ((M i j : ℝ) + H) * ((2 ^ bits : ℕ) : ℝ) ^ i
  rowBias := fun i => (H : ℝ) * (∑ j ∈ Finset.range b, (M i j : ℝ)) + b * (H : ℝ) ^ 2

/-- Only additions, subtractions, multiplications, divisions and comparisons
act on field values. The binary-search depth `bits` fixes the radix. -/
noncomputable def packedMatvecQuery (bits a b : ℕ) (data : PackedMatrixData)
    (v : ℕ → ℝ) : List ℝ :=
  if a = 0 then [] else
    let x := ∑ j ∈ Finset.range b, data.columns j * (v j + data.bound)
    let vectorBias := data.bound * (∑ j ∈ Finset.range b, v j)
    (dyadicUnpackFast data.radix bits a x data.width).mapIdx fun i digit =>
      digit - data.rowBias i - vectorBias

theorem prepared_column_eq (bits a b : ℕ) (H : ℤ) (M : ℕ → ℕ → ℤ)
    (hM : ∀ i < a, ∀ j < b, -H ≤ M i j) (j : ℕ) (hj : j < b) :
    (preparePackedMatrix bits a b H M).columns j =
      (packedColumn (2 ^ bits) a H M j : ℝ) := by
  simp only [preparePackedMatrix, packedColumn, radixEncode_eq_sum,
    Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  apply Finset.sum_congr rfl
  intro i hi
  have hnonneg : 0 ≤ M i j + H := by
    have := hM i (Finset.mem_range.mp hi) j hj
    omega
  have hcast : ((M i j + H).toNat : ℝ) = ((M i j + H : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnonneg
  rw [hcast, Int.cast_add]

theorem prepared_product_eq (bits a b : ℕ) (H : ℤ) (M : ℕ → ℕ → ℤ) (v : ℕ → ℤ)
    (hM : ∀ i < a, ∀ j < b, -H ≤ M i j) (hv : ∀ j < b, -H ≤ v j) :
    (∑ j ∈ Finset.range b, (preparePackedMatrix bits a b H M).columns j *
      ((v j : ℝ) + H)) = (packedProduct (2 ^ bits) a b H M v : ℝ) := by
  simp only [packedProduct, Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [prepared_column_eq bits a b H M hM j (Finset.mem_range.mp hj)]
  have hnonneg : 0 ≤ v j + H := by have := hv j (Finset.mem_range.mp hj); omega
  have hcast : ((v j + H).toNat : ℝ) = ((v j + H : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnonneg
  rw [hcast, Int.cast_add]

theorem packedMatvecQuery_correct (n a b bits : ℕ) (H : ℤ) (hH : 1 ≤ H)
    (hb : b ≤ n) (hD : (4 * n : ℤ) * H ^ 2 < (2 ^ bits : ℕ))
    (M : ℕ → ℕ → ℤ) (v : ℕ → ℤ)
    (hM : ∀ i < a, ∀ j < b, -H ≤ M i j ∧ M i j ≤ H)
    (hv : ∀ j < b, -H ≤ v j ∧ v j ≤ H) :
    packedMatvecQuery bits a b (preparePackedMatrix bits a b H M) (fun j => (v j : ℝ)) =
      (List.range a).map (fun i => ((∑ j ∈ Finset.range b, M i j * v j : ℤ) : ℝ)) := by
  by_cases ha : a = 0
  · subst a
    simp [packedMatvecQuery]
  have hprod := prepared_product_eq bits a b H M v (fun i hi j hj => (hM i hi j hj).1)
    (fun j hj => (hv j hj).1)
  simp only [preparePackedMatrix] at hprod
  simp only [packedMatvecQuery, ha, ite_false, preparePackedMatrix, dyadicUnpackFast_eq]
  rw [hprod, packedProduct_eq_radixEncode]
  rw [dyadicUnpack_correct bits a _
    (fun i hi => biasedDigit_bound n a b (2 ^ bits) H hH hb hD M v hM hv i hi)]
  apply List.ext_getElem
  · simp
  · intro i hi hri
    have hia : i < a := by simpa using hri
    simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range]
    have h := packedProduct_unbias a b H M v (fun i hi j hj => (hM i hi j hj).1)
      (fun j hj => (hv j hj).1) i hia
    have hr := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at hr
    push_cast
    linarith

/-- A charge for the explicit query: at most four operations per vector entry
to form the two sums, one multiplication for the common vector bias, two
subtractions per output, and the actual radix-decoding recursion charge. -/
noncomputable def packedMatvecQueryWork (bits a b : ℕ) (data : PackedMatrixData)
    (v : ℕ → ℝ) : ℕ :=
  if a = 0 then 0 else
    let x := ∑ j ∈ Finset.range b, data.columns j * (v j + data.bound)
    4 * b + 1 + 2 * a + dyadicUnpackWork data.radix bits a x data.width

theorem packedMatvecQueryWork_le (bits a b : ℕ) (data : PackedMatrixData)
    (v : ℕ → ℝ) :
    packedMatvecQueryWork bits a b data v ≤ a * (4 * bits + 5) + 4 * b + 1 := by
  unfold packedMatvecQueryWork
  split
  · omega
  have h := dyadicUnpackWork_le data.radix bits a
    (∑ j ∈ Finset.range b, data.columns j * (v j + data.bound)) data.width
  nlinarith

theorem packedMatvecQueryWork_linear (bits a b : ℕ) (data : PackedMatrixData)
    (v : ℕ → ℝ) :
    packedMatvecQueryWork bits a b data v ≤ 6 * (a + b) * (bits + 1) := by
  by_cases ha : a = 0
  · simp [packedMatvecQueryWork, ha]
  · have h := packedMatvecQueryWork_le bits a b data v
    have hap : 1 ≤ a := by omega
    nlinarith

/-- The integer packing construction and its query charge, for every legal
matrix and vector, with the source's exact factor `4 n H²` and any power-of-two
radix. Array accesses and structural recursion are not field operations in
this supporting cost model. The full register-machine simulation is separate. -/
theorem integer_packing (n a b bits : ℕ) (H : ℤ) (hH : 1 ≤ H)
    (_ha : a ≤ n) (hb : b ≤ n) (hD : (4 * n : ℤ) * H ^ 2 < (2 ^ bits : ℕ))
    (M : ℕ → ℕ → ℤ) (v : ℕ → ℤ)
    (hM : ∀ i < a, ∀ j < b, -H ≤ M i j ∧ M i j ≤ H)
    (hv : ∀ j < b, -H ≤ v j ∧ v j ≤ H) :
    packedMatvecQuery bits a b (preparePackedMatrix bits a b H M) (fun j => (v j : ℝ)) =
      (List.range a).map (fun i => ((∑ j ∈ Finset.range b, M i j * v j : ℤ) : ℝ)) ∧
    packedMatvecQueryWork bits a b (preparePackedMatrix bits a b H M) (fun j => (v j : ℝ)) ≤
      6 * (a + b) * (bits + 1) := by
  exact ⟨packedMatvecQuery_correct n a b bits H hH hb hD M v hM hv,
    packedMatvecQueryWork_linear bits a b _ _⟩

/-! Spectral-definition fidelity bridges. -/

noncomputable def spectralGap {n : ℕ} (B : CMatrix n) : ℝ :=
  sInf {r : ℝ | ∃ (eigenvals μ : ℂ), eigenvals ≠ μ ∧ B.charpoly.IsRoot eigenvals ∧
    B.charpoly.IsRoot μ ∧ r = ‖eigenvals - μ‖}

theorem charpoly_of_diagonalization {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) :
    B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (eigenvals i)) := by
  rw [hB, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hWX, Matrix.one_mul,
    Matrix.charpoly_diagonal]

theorem isRoot_of_diagonalization_iff {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (z : ℂ) :
    B.charpoly.IsRoot z ↔ ∃ i : Fin n, z = eigenvals i := by
  rw [charpoly_of_diagonalization B X W eigenvals hWX hB, Polynomial.isRoot_prod]
  simp [Polynomial.IsRoot, sub_eq_zero]

theorem charpoly_separable_iff_injective {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) :
    B.charpoly.Separable ↔ Function.Injective eigenvals := by
  rw [charpoly_of_diagonalization B X W eigenvals hWX hB,
    Polynomial.separable_prod_X_sub_C_iff]

theorem spectralGap_eq_pairwise_inf {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (hinj : Function.Injective eigenvals) :
    spectralGap B = sInf {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = ‖eigenvals i - eigenvals j‖} := by
  unfold spectralGap
  congr 1
  ext r
  constructor
  · rintro ⟨z, w, hne, hz, hw, hr⟩
    obtain ⟨i, rfl⟩ := (isRoot_of_diagonalization_iff B X W eigenvals hWX hB z).mp hz
    obtain ⟨j, rfl⟩ := (isRoot_of_diagonalization_iff B X W eigenvals hWX hB w).mp hw
    exact ⟨i, j, fun hij => hne (congrArg eigenvals hij), hr⟩
  · rintro ⟨i, j, hij, hr⟩
    exact ⟨eigenvals i, eigenvals j, fun h => hij (hinj h),
      (isRoot_of_diagonalization_iff B X W eigenvals hWX hB _).mpr ⟨i, rfl⟩,
      (isRoot_of_diagonalization_iff B X W eigenvals hWX hB _).mpr ⟨j, rfl⟩, hr⟩

theorem spectralGap_is_positive_minimum {n : ℕ} (hn : 2 ≤ n) (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (hinj : Function.Injective eigenvals) :
    0 < spectralGap B ∧
      (∃ i j : Fin n, i ≠ j ∧ spectralGap B = ‖eigenvals i - eigenvals j‖) ∧
      ∀ i j : Fin n, i ≠ j → spectralGap B ≤ ‖eigenvals i - eigenvals j‖ := by
  let S : Set ℝ := {r | ∃ i j : Fin n, i ≠ j ∧ r = ‖eigenvals i - eigenvals j‖}
  have hfinite : S.Finite := by
    apply (Set.finite_range (fun p : Fin n × Fin n => ‖eigenvals p.1 - eigenvals p.2‖)).subset
    rintro r ⟨i, j, hij, rfl⟩
    exact ⟨(i, j), rfl⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hnonempty : S.Nonempty := ⟨‖eigenvals i0 - eigenvals i1‖, i0, i1, h01, rfl⟩
  have hmin := hnonempty.isLeast_csInf hfinite
  have hgap : spectralGap B = sInf S := spectralGap_eq_pairwise_inf B X W eigenvals hWX hB hinj
  obtain ⟨i, j, hij, hdist⟩ := hmin.1
  have hpos : (0 : ℝ) < sInf S := by
    rw [hdist]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hij (hinj h)))
  refine ⟨by simpa only [hgap] using hpos, ⟨i, j, hij, hgap.trans hdist⟩, ?_⟩
  intro i j hij
  rw [hgap]
  exact hmin.2 ⟨i, j, hij, rfl⟩

theorem eigenbasisConditionNumber_nonneg {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) :
    0 ≤ eigenbasisConditionNumber B := by
  apply le_csInf
  · exact ⟨‖X‖ * ‖W‖, X, W, eigenvals, hXW, hWX, hB, rfl⟩
  · rintro c ⟨X', W', _, _, _, _, rfl⟩
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem one_le_eigenbasisConditionNumber {n : ℕ} (hn : 1 ≤ n) (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) :
    1 ≤ eigenbasisConditionNumber B := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply le_csInf
  · exact ⟨‖X‖ * ‖W‖, X, W, eigenvals, hXW, hWX, hB, rfl⟩
  · rintro c ⟨X', W', _, hXW', _, _, rfl⟩
    calc
      (1 : ℝ) = ‖(1 : CMatrix n)‖ := (norm_one).symm
      _ = ‖X' * W'‖ := congrArg norm hXW'.symm
      _ ≤ ‖X'‖ * ‖W'‖ := norm_mul_le _ _

/-- The inverse-certificate formulation has exactly the same infimum as the
source definition over invertible eigenbases and their actual inverses. -/
theorem eigenbasisConditionNumber_eq_nonsingular_inf {n : ℕ} (B : CMatrix n) :
    eigenbasisConditionNumber B =
      sInf {c : ℝ | ∃ (X : CMatrix n) (eigenvals : Fin n → ℂ), IsUnit X ∧
        B = X * Matrix.diagonal eigenvals * X⁻¹ ∧ c = ‖X‖ * ‖X⁻¹‖} := by
  unfold eigenbasisConditionNumber
  congr 1
  ext c
  constructor
  · rintro ⟨X, W, eigenvals, hXW, hWX, hB, hc⟩
    have hunit : IsUnit X := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro hdet
      have h := congrArg Matrix.det hXW
      rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h
      exact zero_ne_one h
    have hinv : X⁻¹ = W := Matrix.inv_eq_left_inv hWX
    exact ⟨X, eigenvals, hunit, by simpa only [hinv] using hB,
      by simpa only [hinv] using hc⟩
  · rintro ⟨X, eigenvals, hunit, hB, hc⟩
    have hdet := (Matrix.isUnit_iff_isUnit_det X).mp hunit
    exact ⟨X, X⁻¹, eigenvals, Matrix.mul_nonsing_inv X hdet,
      Matrix.nonsing_inv_mul X hdet, hB, hc⟩

/-! Actual finite register program for binary digit search. -/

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

structure MachineState where
  pc : ℕ
  registers : ℕ → ℝ
  indices : ℕ → ℕ
  memory : ℕ → ℝ

abbrev Program := List Instruction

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

def Halted (p : Program) (s : MachineState) : Prop := p[s.pc]? = some .halt


/-- A fixed twelve-instruction program. Real registers: 0 residual, 1 width,
2 accumulator/output, 3 half-width, 4 constant two. Index register 0 is fuel.
It performs real arithmetic and comparisons, with no floor or integer division. -/
def dyadicProgram : Program := [
  .literal 4 2 1,
  .literal 2 0 2,
  .indexLiteral 1 0 3,
  .indexLiteral 2 1 4,
  .indexBranchLT 1 0 5 11,
  .div 3 1 4 6,
  .branchLT 0 3 9 7,
  .sub 0 0 3 8,
  .add 2 2 3 9,
  .copy 1 3 10,
  .indexSub 0 0 2 4,
  .halt]

theorem execute_add (p : Program) (t u : ℕ) (s : MachineState) :
    execute p (t + u) s = (execute p t s).bind (execute p u) := by
  induction t generalizing s with
  | zero => simp [execute]
  | succ t ih =>
    simp only [Nat.succ_add, execute]
    cases h : step p s with
    | none => simp
    | some s' => simpa using ih s'

noncomputable def dyadicRoundLow (s : MachineState) (k : ℕ) : MachineState :=
  {s with
    pc := 4
    registers := Function.update (Function.update s.registers 3 (s.registers 1 / 2))
      1 (s.registers 1 / 2)
    indices := Function.update s.indices 0 k}

noncomputable def dyadicRoundHigh (s : MachineState) (k : ℕ) : MachineState :=
  {s with
    pc := 4
    registers := Function.update (Function.update (Function.update
      (Function.update s.registers 3 (s.registers 1 / 2))
      0 (s.registers 0 - s.registers 1 / 2))
      2 (s.registers 2 + s.registers 1 / 2)) 1 (s.registers 1 / 2)
    indices := Function.update s.indices 0 k}

theorem dyadicRoundLow_execution (s : MachineState) (k : ℕ)
    (hpc : s.pc = 4) (hk : s.indices 0 = k + 1) (hz : s.indices 1 = 0)
    (ho : s.indices 2 = 1) (ht : s.registers 4 = 2)
    (hx : s.registers 0 < s.registers 1 / 2) :
    execute dyadicProgram 5 s = some (dyadicRoundLow s k) := by
  simp [execute, step, dyadicProgram, hpc, hk, hz, ho, ht, hx, dyadicRoundLow]

theorem dyadicRoundHigh_execution (s : MachineState) (k : ℕ)
    (hpc : s.pc = 4) (hk : s.indices 0 = k + 1) (hz : s.indices 1 = 0)
    (ho : s.indices 2 = 1) (ht : s.registers 4 = 2)
    (hx : ¬ s.registers 0 < s.registers 1 / 2) :
    execute dyadicProgram 7 s = some (dyadicRoundHigh s k) := by
  simp [execute, step, dyadicProgram, hpc, hk, hz, ho, ht, hx, dyadicRoundHigh]

theorem dyadicProgram_loop (k : ℕ) (s : MachineState)
    (hpc : s.pc = 4) (hk : s.indices 0 = k) (hz : s.indices 1 = 0)
    (ho : s.indices 2 = 1) (ht : s.registers 4 = 2) :
    ∃ (t : ℕ) (s' : MachineState), execute dyadicProgram t s = some s' ∧
      Halted dyadicProgram s' ∧
      s'.registers 2 = s.registers 2 + dyadicSelect k (s.registers 0) (s.registers 1) ∧
      t ≤ 7 * k + 1 := by
  induction k generalizing s with
  | zero =>
    refine ⟨1, {s with pc := 11}, ?_, ?_, ?_, by omega⟩
    · simp [execute, step, dyadicProgram, hpc, hk, hz]
    · simp [Halted, dyadicProgram]
    · simp [dyadicSelect]
  | succ k ih =>
    by_cases hx : s.registers 0 < s.registers 1 / 2
    · let r := dyadicRoundLow s k
      have hround := dyadicRoundLow_execution s k hpc hk hz ho ht hx
      obtain ⟨t, s', he, hh, hv, hc⟩ := ih r rfl
        (by simp [r, dyadicRoundLow]) (by simp [r, dyadicRoundLow, hz])
        (by simp [r, dyadicRoundLow, ho]) (by simp [r, dyadicRoundLow, ht])
      refine ⟨5 + t, s', ?_, hh, ?_, by omega⟩
      · rw [execute_add, hround]
        exact he
      · simp only [dyadicSelect, hx, ite_true]
        simpa [r, dyadicRoundLow] using hv
    · let r := dyadicRoundHigh s k
      have hround := dyadicRoundHigh_execution s k hpc hk hz ho ht hx
      obtain ⟨t, s', he, hh, hv, hc⟩ := ih r rfl
        (by simp [r, dyadicRoundHigh]) (by simp [r, dyadicRoundHigh, hz])
        (by simp [r, dyadicRoundHigh, ho]) (by simp [r, dyadicRoundHigh, ht])
      refine ⟨7 + t, s', ?_, hh, ?_, by omega⟩
      · rw [execute_add, hround]
        exact he
      · simp only [dyadicSelect, hx, ite_false]
        have hv' : s'.registers 2 = s.registers 2 + s.registers 1 / 2 +
            dyadicSelect k (s.registers 0 - s.registers 1 / 2) (s.registers 1 / 2) := by
          simpa [r, dyadicRoundHigh] using hv
        linarith

noncomputable def dyadicInput (k : ℕ) (x width : ℝ) : MachineState where
  pc := 0
  registers := fun r => if r = 0 then x else if r = 1 then width else 0
  indices := fun r => if r = 0 then k else 0
  memory := fun _ => 0

noncomputable def dyadicReady (k : ℕ) (x width : ℝ) : MachineState :=
  {dyadicInput k x width with
    pc := 4
    registers := Function.update (Function.update (dyadicInput k x width).registers 4 2) 2 0
    indices := Function.update (Function.update (dyadicInput k x width).indices 1 0) 2 1}

theorem dyadicProgram_setup (k : ℕ) (x width : ℝ) :
    execute dyadicProgram 4 (dyadicInput k x width) = some (dyadicReady k x width) := by
  simp [execute, step, dyadicProgram, dyadicInput, dyadicReady]

theorem dyadicProgram_correct (k : ℕ) (x width : ℝ) :
    ∃ (t : ℕ) (s : MachineState),
      execute dyadicProgram t (dyadicInput k x width) = some s ∧
      Halted dyadicProgram s ∧ s.registers 2 = dyadicSelect k x width ∧
      t ≤ 7 * k + 5 := by
  obtain ⟨t, s, he, hh, hv, hc⟩ := dyadicProgram_loop k (dyadicReady k x width) rfl
    (by simp [dyadicReady, dyadicInput]) (by simp [dyadicReady, dyadicInput])
    (by simp [dyadicReady, dyadicInput]) (by simp [dyadicReady, dyadicInput])
  refine ⟨4 + t, s, ?_, hh, ?_, by omega⟩
  · rw [execute_add, dyadicProgram_setup]
    exact he
  · simpa [dyadicReady, dyadicInput] using hv

/-- Actual guarded machine execution recovers the weighted digit for every
input in the specified cell. The program is independent of k, q, x and w. -/
theorem dyadicProgram_digit (k q : ℕ) (x w : ℝ) (hw : 0 < w)
    (hq : q < 2 ^ k) (hxlo : (q : ℝ) * w ≤ x)
    (hxhi : x < ((q : ℝ) + 1) * w) :
    ∃ (t : ℕ) (s : MachineState),
      execute dyadicProgram t (dyadicInput k x ((2 : ℝ) ^ k * w)) = some s ∧
      Halted dyadicProgram s ∧ s.registers 2 = (q : ℝ) * w ∧ t ≤ 7 * k + 5 := by
  obtain ⟨t, s, he, hh, hv, hc⟩ := dyadicProgram_correct k x ((2 : ℝ) ^ k * w)
  exact ⟨t, s, he, hh, hv.trans (dyadicSelect_correct k q x w hw hq hxlo hxhi), hc⟩

/-! Euclidean norm and basis-projector conditioning estimates. -/

open WithLp

/-- An explicitly named scalar sum; it never installs a competing matrix norm. -/
noncomputable def frobeniusSquared {n : ℕ} (A : CMatrix n) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem frobeniusSquared_nonneg {n : ℕ} (A : CMatrix n) : 0 ≤ frobeniusSquared A := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

theorem mulVec_row_square_bound {n : ℕ} (A : CMatrix n) (v : Fin n → ℂ) (i : Fin n) :
    ‖∑ j, A i j * v j‖ ^ 2 ≤ (∑ j, ‖A i j‖ ^ 2) * (∑ j, ‖v j‖ ^ 2) := by
  have hnorm : ‖∑ j, A i j * v j‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun j => A i j * v j)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖v j‖))

theorem operatorNorm_le_frobeniusSqrt {n : ℕ} (A : CMatrix n) :
    ‖A‖ ≤ Real.sqrt (frobeniusSquared A) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).opNorm_le_bound (Real.sqrt_nonneg _) ?_
  intro v
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A v‖ ^ 2 ≤ frobeniusSquared A * ‖v‖ ^ 2 := by
    calc
      _ = ∑ i, ‖∑ j, A i j * v j‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      _ ≤ ∑ i, (∑ j, ‖A i j‖ ^ 2) * (∑ j, ‖v j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => mulVec_row_square_bound A v i
      _ = frobeniusSquared A * ‖v‖ ^ 2 := by
        rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq]
        rfl
  have heq : (Real.sqrt (frobeniusSquared A) * ‖v‖) ^ 2 = frobeniusSquared A * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (frobeniusSquared_nonneg A)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    (hsq.trans_eq heq.symm)

theorem operatorNorm_square_le_frobeniusSquared {n : ℕ} (A : CMatrix n) :
    ‖A‖ ^ 2 ≤ frobeniusSquared A := by
  calc
    _ ≤ Real.sqrt (frobeniusSquared A) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (operatorNorm_le_frobeniusSqrt A) 2
    _ = _ := Real.sq_sqrt (frobeniusSquared_nonneg A)

theorem conditionNumber_le_from_column_row_bounds {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (Q : ℝ) (hQ : 0 ≤ Q)
    (hcols : ∀ j, ∑ i, ‖X i j‖ ^ 2 ≤ 1)
    (hrows : ∀ i, ∑ j, ‖W i j‖ ^ 2 ≤ Q ^ 2) :
    eigenbasisConditionNumber B ≤ (n : ℝ) * Q := by
  have hX : ‖X‖ ^ 2 ≤ n := by
    apply (operatorNorm_square_le_frobeniusSquared X).trans
    unfold frobeniusSquared
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcols j)
  have hW : ‖W‖ ^ 2 ≤ (n : ℝ) * Q ^ 2 := by
    apply (operatorNorm_square_le_frobeniusSquared W).trans
    simpa [frobeniusSquared] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hrows i)
  apply (conditionNumber_le_given_basis B X W eigenvals hXW hWX hB).trans
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) hQ)).mp
  calc
    (‖X‖ * ‖W‖) ^ 2 = ‖X‖ ^ 2 * ‖W‖ ^ 2 := mul_pow _ _ _
    _ ≤ (n : ℝ) * ((n : ℝ) * Q ^ 2) :=
      mul_le_mul hX hW (sq_nonneg _) (Nat.cast_nonneg _)
    _ = ((n : ℝ) * Q) ^ 2 := by ring

def outerProduct {n : ℕ} (x y : Fin n → ℂ) : CMatrix n := fun i j => x i * star (y j)

theorem outerProduct_operatorNorm {n : ℕ} (x y : Fin n → ℂ) :
    ‖outerProduct x y‖ =
      ‖(toLp 2 x : EuclideanSpace ℂ (Fin n))‖ * ‖(toLp 2 y : EuclideanSpace ℂ (Fin n))‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  have heq : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (outerProduct x y) =
      InnerProductSpace.rankOne ℂ (toLp 2 x) (toLp 2 y) := by
    ext v i
    simp [outerProduct, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      InnerProductSpace.rankOne_apply, PiLp.inner_apply, RCLike.inner_apply,
      Finset.mul_sum, mul_comm, mul_left_comm]
  rw [heq, InnerProductSpace.norm_rankOne]

def basisProjector {n : ℕ} (X W : CMatrix n) (i : Fin n) : CMatrix n :=
  outerProduct (fun j => X j i) (fun j => star (W i j))

@[simp] theorem basisProjector_apply {n : ℕ} (X W : CMatrix n) (i r c : Fin n) :
    basisProjector X W i r c = X r i * W i c := by
  simp [basisProjector, outerProduct]

theorem basisProjector_square_norm {n : ℕ} (X W : CMatrix n) (i : Fin n) :
    ‖basisProjector X W i‖ ^ 2 = (∑ j, ‖X j i‖ ^ 2) * (∑ j, ‖W i j‖ ^ 2) := by
  simp [basisProjector, outerProduct_operatorNorm, mul_pow, EuclideanSpace.norm_sq_eq]

theorem basisProjector_idempotent {n : ℕ} (X W : CMatrix n) (hWX : W * X = 1)
    (i : Fin n) : basisProjector X W i * basisProjector X W i = basisProjector X W i := by
  have hdiag : ∑ j, W i j * X j i = 1 := by
    simpa [Matrix.mul_apply] using congrArg (fun M : CMatrix n => M i i) hWX
  ext r c
  simp only [Matrix.mul_apply, basisProjector_apply]
  calc
    _ = X r i * (∑ j, W i j * X j i) * W i c := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by rw [hdiag]; ring

theorem basisProjector_nonzero {n : ℕ} (X W : CMatrix n) (hWX : W * X = 1)
    (i : Fin n) : basisProjector X W i ≠ 0 := by
  intro hzero
  have htrace : ∑ j, basisProjector X W i j j = 1 := by
    simpa [Matrix.mul_apply, mul_comm] using congrArg (fun M : CMatrix n => M i i) hWX
  rw [hzero] at htrace
  simp at htrace

theorem one_le_basisProjector_norm {n : ℕ} (X W : CMatrix n) (hWX : W * X = 1)
    (i : Fin n) : 1 ≤ ‖basisProjector X W i‖ := by
  have hp := norm_pos_iff.mpr (basisProjector_nonzero X W hWX i)
  have hm := norm_mul_le (basisProjector X W i) (basisProjector X W i)
  rw [basisProjector_idempotent X W hWX i] at hm
  nlinarith

theorem conditionNumber_le_projector_bound {n : ℕ} (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W) (Q : ℝ) (hQ : 0 ≤ Q)
    (hcols : ∀ j, ∑ i, ‖X i j‖ ^ 2 = 1)
    (hprojectors : ∀ i, ‖basisProjector X W i‖ ≤ Q) :
    eigenbasisConditionNumber B ≤ (n : ℝ) * Q := by
  apply conditionNumber_le_from_column_row_bounds B X W eigenvals hXW hWX hB Q hQ
    (fun j => (hcols j).le)
  intro i
  have hnorm : ‖basisProjector X W i‖ ^ 2 = ∑ j, ‖W i j‖ ^ 2 := by
    rw [basisProjector_square_norm, hcols i, one_mul]
  rw [← hnorm]
  exact pow_le_pow_left₀ (norm_nonneg _) (hprojectors i) 2

theorem conditionNumber_le_max_projector {n : ℕ} (hn : 1 ≤ n) (B X W : CMatrix n)
    (eigenvals : Fin n → ℂ) (hXW : X * W = 1) (hWX : W * X = 1)
    (hB : B = X * Matrix.diagonal eigenvals * W)
    (hcols : ∀ j, ∑ i, ‖X i j‖ ^ 2 = 1) :
    eigenbasisConditionNumber B ≤ (n : ℝ) * ⨆ i, ‖basisProjector X W i‖ := by
  have hbounded := (Set.finite_range (fun i => ‖basisProjector X W i‖)).bddAbove
  have hproj : ∀ i, ‖basisProjector X W i‖ ≤ ⨆ j, ‖basisProjector X W j‖ :=
    fun i => le_ciSup hbounded i
  let i0 : Fin n := ⟨0, by omega⟩
  exact conditionNumber_le_projector_bound B X W eigenvals hXW hWX hB _
    ((norm_nonneg _).trans (hproj i0)) hcols hproj

/-! Attributed Koebe quarter theorem and inverse-branch geometry. -/

/-- Reused Koebe quarter theorem (Geoffrey Irving, Ray, pinned in vendor/ray).
This is an analytic sublemma, not the collision count or its covering argument. -/
theorem univalent_disk_quarter (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (ha : AnalyticOnNhd ℂ f (Metric.ball c R)) (hi : Set.InjOn f (Metric.ball c R)) :
    Metric.ball (f c) (R * ‖deriv f c‖ / 4) ⊆ f '' Metric.ball c R := by
  exact koebe_quarter' ha hi

/-- The geometric step used for a degree-one inverse branch in Lemma 2.1.
Constructing that branch and counting moving/stationary collisions is separate. -/
theorem univalent_branch_captures_neighbour (f : ℂ → ℂ) (R : ℝ) (μ : ℂ)
    (ha : AnalyticOnNhd ℂ f (Metric.ball 0 R)) (hi : Set.InjOn f (Metric.ball 0 R))
    (hmarked : 4 * ‖μ - f 0‖ < R * ‖deriv f 0‖) :
    ∃ t : ℂ, ‖t‖ < R ∧ f t = μ := by
  have hm : μ ∈ Metric.ball (f 0) (R * ‖deriv f 0‖ / 4) := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  obtain ⟨t, ht, hf⟩ := univalent_disk_quarter f 0 R ha hi hm
  exact ⟨t, by simpa only [Metric.mem_ball, dist_zero_right] using ht, hf⟩

/-! Exact sign moments, deterministic selection and basis overlaps. -/

noncomputable def signSecondMoment (z : ℂ) (S : ℝ) : ℝ := Complex.normSq z + S

noncomputable def signFourthMoment (z : ℂ) (S : ℝ) (T : ℂ) (U : ℝ) : ℝ :=
  (Complex.normSq z) ^ 2 + 4 * Complex.normSq z * S +
    2 * ((star z) ^ 2 * T).re + 2 * S ^ 2 + Complex.normSq T - 2 * U

theorem signSecondMoment_average (z c : ℂ) (S : ℝ) :
    signSecondMoment (z + c) (S - Complex.normSq c) +
      signSecondMoment (z - c) (S - Complex.normSq c) = 2 * signSecondMoment z S := by
  simp [signSecondMoment, Complex.normSq_apply]
  ring

theorem signFourthMoment_average (z c : ℂ) (S : ℝ) (T : ℂ) (U : ℝ) :
    signFourthMoment (z + c) (S - Complex.normSq c) (T - c ^ 2)
      (U - (Complex.normSq c) ^ 2) +
    signFourthMoment (z - c) (S - Complex.normSq c) (T - c ^ 2)
      (U - (Complex.normSq c) ^ 2) = 2 * signFourthMoment z S T U := by
  simp [signFourthMoment, Complex.normSq_apply, pow_two,
    Complex.mul_re, Complex.mul_im]
  ring

noncomputable def signScore (z : ℂ) (S : ℝ) (T : ℂ) (U N : ℝ) : ℝ :=
  signSecondMoment z S / N - signFourthMoment z S T U / (6 * N ^ 2)

theorem signScore_average (z c : ℂ) (S : ℝ) (T : ℂ) (U N : ℝ) :
    signScore (z + c) (S - Complex.normSq c) (T - c ^ 2)
      (U - (Complex.normSq c) ^ 2) N +
    signScore (z - c) (S - Complex.normSq c) (T - c ^ 2)
      (U - (Complex.normSq c) ^ 2) N = 2 * signScore z S T U N := by
  unfold signScore
  rw [sub_add_sub_comm, ← add_div, ← add_div, signSecondMoment_average,
    signFourthMoment_average]
  ring

noncomputable def signEnergy {m : ℕ} (coeffs : List (Fin m → ℂ)) (i : Fin m) : ℝ :=
  (coeffs.map (fun c => Complex.normSq (c i))).sum

noncomputable def signSquareSum {m : ℕ} (coeffs : List (Fin m → ℂ)) (i : Fin m) : ℂ :=
  (coeffs.map (fun c => (c i) ^ 2)).sum

noncomputable def signFourthSum {m : ℕ} (coeffs : List (Fin m → ℂ)) (i : Fin m) : ℝ :=
  (coeffs.map (fun c => (Complex.normSq (c i)) ^ 2)).sum

noncomputable def signPotential {m : ℕ} (γ N : Fin m → ℝ) (currentSum : Fin m → ℂ)
    (coeffs : List (Fin m → ℂ)) : ℝ :=
  ∑ i, γ i * signScore (currentSum i) (signEnergy coeffs i) (signSquareSum coeffs i)
    (signFourthSum coeffs i) (N i)

theorem signPotential_average {m : ℕ} (γ N : Fin m → ℝ) (currentSum c : Fin m → ℂ)
    (coeffs : List (Fin m → ℂ)) :
    signPotential γ N (fun i => currentSum i + c i) coeffs +
      signPotential γ N (fun i => currentSum i - c i) coeffs =
      2 * signPotential γ N currentSum (c :: coeffs) := by
  simp only [signPotential, signEnergy, signSquareSum, signFourthSum, List.map_cons,
    List.sum_cons, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have h := signScore_average (currentSum i) (c i)
    (Complex.normSq (c i) + (coeffs.map (fun d => Complex.normSq (d i))).sum)
    ((c i) ^ 2 + (coeffs.map (fun d => (d i) ^ 2)).sum)
    ((Complex.normSq (c i)) ^ 2 + (coeffs.map (fun d => (Complex.normSq (d i)) ^ 2)).sum)
    (N i)
  simp only [add_sub_cancel_left] at h
  linear_combination γ i * h

/-- Deterministic conditional expectation: choose the plus sign on a tie. -/
noncomputable def greedySignSum {m : ℕ} (γ N : Fin m → ℝ) :
    (Fin m → ℂ) → List (Fin m → ℂ) → (Fin m → ℂ)
  | currentSum, [] => currentSum
  | currentSum, c :: coeffs =>
      let plus := fun i => currentSum i + c i
      let minus := fun i => currentSum i - c i
      if signPotential γ N minus coeffs ≤ signPotential γ N plus coeffs
      then greedySignSum γ N plus coeffs
      else greedySignSum γ N minus coeffs

theorem greedySignSum_potential {m : ℕ} (γ N : Fin m → ℝ) (currentSum : Fin m → ℂ)
    (coeffs : List (Fin m → ℂ)) :
    signPotential γ N currentSum coeffs ≤ signPotential γ N (greedySignSum γ N currentSum coeffs) [] := by
  induction coeffs generalizing currentSum with
  | nil => simp [greedySignSum]
  | cons c coeffs ih =>
    have havg := signPotential_average γ N currentSum c coeffs
    simp only [greedySignSum]
    split
    next h =>
      apply le_trans _ (ih (fun i => currentSum i + c i))
      linarith
    next h =>
      apply le_trans _ (ih (fun i => currentSum i - c i))
      linarith

noncomputable def signedFormSum {m : ℕ} (signs : List Bool)
    (coeffs : List (Fin m → ℂ)) (i : Fin m) : ℂ :=
  (List.zipWith (fun s c => (if s then (1 : ℂ) else -1) * c i) signs coeffs).sum

theorem greedySignSum_has_signs {m : ℕ} (γ N : Fin m → ℝ) (currentSum : Fin m → ℂ)
    (coeffs : List (Fin m → ℂ)) :
    ∃ signs : List Bool, signs.length = coeffs.length ∧
      greedySignSum γ N currentSum coeffs = fun i => currentSum i + signedFormSum signs coeffs i := by
  induction coeffs generalizing currentSum with
  | nil => exact ⟨[], rfl, by funext i; simp [greedySignSum, signedFormSum]⟩
  | cons c coeffs ih =>
    simp only [greedySignSum]
    split
    · obtain ⟨signs, hlen, hout⟩ := ih (fun i => currentSum i + c i)
      refine ⟨true :: signs, by simpa using congrArg Nat.succ hlen, ?_⟩
      rw [hout]
      funext i
      simp [signedFormSum, add_assoc]
    · obtain ⟨signs, hlen, hout⟩ := ih (fun i => currentSum i - c i)
      refine ⟨false :: signs, by simpa using congrArg Nat.succ hlen, ?_⟩
      rw [hout]
      funext i
      simp [signedFormSum]
      ring

theorem signFourthSum_nonneg {m : ℕ} (coeffs : List (Fin m → ℂ)) (i : Fin m) :
    0 ≤ signFourthSum coeffs i := by
  induction coeffs with
  | nil => simp [signFourthSum]
  | cons c coeffs ih => simpa [signFourthSum] using add_nonneg (sq_nonneg (Complex.normSq (c i))) ih

theorem signSquareSum_norm_le_energy {m : ℕ} (coeffs : List (Fin m → ℂ)) (i : Fin m) :
    ‖signSquareSum coeffs i‖ ≤ signEnergy coeffs i := by
  induction coeffs with
  | nil => simp [signSquareSum, signEnergy]
  | cons c coeffs ih =>
    change ‖(c i) ^ 2 + signSquareSum coeffs i‖ ≤ Complex.normSq (c i) + signEnergy coeffs i
    calc
      _ ≤ ‖(c i) ^ 2‖ + ‖signSquareSum coeffs i‖ := norm_add_le _ _
      _ ≤ ‖(c i) ^ 2‖ + signEnergy coeffs i := add_le_add le_rfl ih
      _ = _ := by rw [norm_pow, Complex.normSq_eq_norm_sq]

theorem signSquareSum_normSq_le_energy_square {m : ℕ} (coeffs : List (Fin m → ℂ)) (i : Fin m) :
    Complex.normSq (signSquareSum coeffs i) ≤ (signEnergy coeffs i) ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (signSquareSum_norm_le_energy coeffs i) 2

theorem signScore_zero_lower (S : ℝ) (T : ℂ) (U : ℝ) (hS : 0 < S)
    (hT : Complex.normSq T ≤ S ^ 2) (hU : 0 ≤ U) :
    (1 / 2 : ℝ) ≤ signScore 0 S T U S := by
  have hfour : 2 * S ^ 2 + Complex.normSq T - 2 * U ≤ 3 * S ^ 2 := by linarith
  have hd : (2 * S ^ 2 + Complex.normSq T - 2 * U) / (6 * S ^ 2) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * S ^ 2)).mpr
    nlinarith
  have hscore : signScore 0 S T U S =
      1 - (2 * S ^ 2 + Complex.normSq T - 2 * U) / (6 * S ^ 2) := by
    simp [signScore, signSecondMoment, signFourthMoment, div_self hS.ne']
  rw [hscore]
  linarith

theorem signPotential_zero_lower {m : ℕ} (γ : Fin m → ℝ) (coeffs : List (Fin m → ℂ))
    (hγ : ∀ i, 0 ≤ γ i) (hN : ∀ i, 0 < signEnergy coeffs i) :
    (∑ i, γ i) / 2 ≤ signPotential γ (signEnergy coeffs) (fun _ => 0) coeffs := by
  calc
    (∑ i, γ i) / 2 = ∑ i, γ i * (1 / 2 : ℝ) := by rw [← Finset.sum_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left
        (signScore_zero_lower _ _ _ (hN i) (signSquareSum_normSq_le_energy_square coeffs i)
          (signFourthSum_nonneg coeffs i)) (hγ i)

noncomputable def signScorePolynomial (z : ℝ) : ℝ := z - z ^ 2 / 6

theorem signScore_terminal (z : ℂ) (N : ℝ) :
    signScore z 0 0 0 N = signScorePolynomial (Complex.normSq z / N) := by
  simp only [signScore, signSecondMoment, signFourthMoment, signScorePolynomial,
    mul_zero, map_zero, Complex.zero_re, add_zero, sub_zero]
  ring

theorem signScorePolynomial_le (z : ℝ) : signScorePolynomial z ≤ 3 / 2 := by
  unfold signScorePolynomial
  nlinarith [sq_nonneg (z - 3)]

theorem signScorePolynomial_bad_le (z : ℝ) (hz : z < 1 / 4) :
    signScorePolynomial z ≤ 1 / 4 := by
  unfold signScorePolynomial
  nlinarith [sq_nonneg z]

theorem signScorePolynomial_weight_bound {m : ℕ} (γ Z : Fin m → ℝ)
    (hγ : ∀ i, 0 ≤ γ i)
    (hscore : (∑ i, γ i) / 2 ≤ ∑ i, γ i * signScorePolynomial (Z i)) :
    (∑ i, γ i) / 5 ≤ ∑ i, if (1 / 4 : ℝ) ≤ Z i then γ i else 0 := by
  have hupper : ∑ i, γ i * signScorePolynomial (Z i) ≤
      (1 / 4 : ℝ) * ∑ i, γ i + (5 / 4 : ℝ) * ∑ i, if (1 / 4 : ℝ) ≤ Z i then γ i else 0 := by
    calc
      _ ≤ ∑ i, ((1 / 4 : ℝ) * γ i + (5 / 4 : ℝ) *
          (if (1 / 4 : ℝ) ≤ Z i then γ i else 0)) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hgood : (1 / 4 : ℝ) ≤ Z i
        · simp only [hgood, ite_true]
          have h := mul_le_mul_of_nonneg_left (signScorePolynomial_le (Z i)) (hγ i)
          nlinarith
        · simp only [hgood, ite_false, mul_zero, add_zero]
          have h := mul_le_mul_of_nonneg_left
            (signScorePolynomial_bad_le (Z i) (lt_of_not_ge hgood)) (hγ i)
          nlinarith
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  linarith

theorem greedySignSum_weight_guarantee {m : ℕ} (γ : Fin m → ℝ)
    (coeffs : List (Fin m → ℂ)) (hγ : ∀ i, 0 ≤ γ i)
    (hN : ∀ i, 0 < signEnergy coeffs i) :
    (∑ i, γ i) / 5 ≤ ∑ i, if (1 / 4 : ℝ) ≤
      Complex.normSq (greedySignSum γ (signEnergy coeffs) (fun _ => 0) coeffs i) /
        signEnergy coeffs i then γ i else 0 := by
  apply signScorePolynomial_weight_bound γ _ hγ
  have h := (signPotential_zero_lower γ coeffs hγ hN).trans
    (greedySignSum_potential γ (signEnergy coeffs) (fun _ => 0) coeffs)
  simpa only [signPotential, signEnergy, signSquareSum, signFourthSum, List.map_nil,
    List.sum_nil, signScore_terminal] using h

theorem exists_weighted_signs {m : ℕ} (γ : Fin m → ℝ)
    (coeffs : List (Fin m → ℂ)) (hγ : ∀ i, 0 ≤ γ i)
    (hN : ∀ i, 0 < signEnergy coeffs i) :
    ∃ signs : List Bool, signs.length = coeffs.length ∧
      (∑ i, γ i) / 5 ≤ ∑ i, if (1 / 4 : ℝ) ≤
        Complex.normSq (signedFormSum signs coeffs i) / signEnergy coeffs i then γ i else 0 := by
  obtain ⟨signs, hlen, hout⟩ := greedySignSum_has_signs γ (signEnergy coeffs) (fun _ => 0) coeffs
  refine ⟨signs, hlen, ?_⟩
  have h := greedySignSum_weight_guarantee γ coeffs hγ hN
  rw [hout] at h
  simpa only [zero_add] using h

theorem exists_two_weighted_signs {m : ℕ} (γ : Fin m → ℝ)
    (left right : List (Fin m → ℂ)) (hγ : ∀ i, 0 ≤ γ i)
    (hL : ∀ i, 0 < signEnergy left i) (hR : ∀ i, 0 < signEnergy right i) :
    ∃ (leftSigns rightSigns : List Bool), leftSigns.length = left.length ∧
      rightSigns.length = right.length ∧
      (∑ i, γ i) / 25 ≤ ∑ i, if
        ((1 / 4 : ℝ) ≤ Complex.normSq (signedFormSum leftSigns left i) / signEnergy left i) ∧
        ((1 / 4 : ℝ) ≤ Complex.normSq (signedFormSum rightSigns right i) / signEnergy right i)
        then γ i else 0 := by
  obtain ⟨leftSigns, hlenL, hweightL⟩ := exists_weighted_signs γ left hγ hL
  let γ' : Fin m → ℝ := fun i => if (1 / 4 : ℝ) ≤
    Complex.normSq (signedFormSum leftSigns left i) / signEnergy left i then γ i else 0
  have hγ' : ∀ i, 0 ≤ γ' i := by
    intro i
    dsimp [γ']
    split
    · exact hγ i
    · exact le_rfl
  obtain ⟨rightSigns, hlenR, hweightR⟩ := exists_weighted_signs γ' right hγ' hR
  refine ⟨leftSigns, rightSigns, hlenL, hlenR, ?_⟩
  have hfirst : (∑ i, γ i) / 5 ≤ ∑ i, γ' i := hweightL
  calc
    (∑ i, γ i) / 25 ≤ (∑ i, γ' i) / 5 := by linarith
    _ ≤ ∑ i, if (1 / 4 : ℝ) ≤
        Complex.normSq (signedFormSum rightSigns right i) / signEnergy right i then γ' i else 0 := hweightR
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hleft : (1 / 4 : ℝ) ≤
          Complex.normSq (signedFormSum leftSigns left i) / signEnergy left i <;>
        by_cases hright : (1 / 4 : ℝ) ≤
          Complex.normSq (signedFormSum rightSigns right i) / signEnergy right i <;>
        simp only [γ', hleft, hright, true_and, false_and, and_true, and_false,
          ite_true, ite_false]

/-- Exact uniform averaging over independent binary signs, with the same sign
applied to every form at a given coordinate. This is a specification, not the
greedy algorithm: it has an exponential evaluation tree. -/
noncomputable def binarySignAverage {m : ℕ} (p : (Fin m → ℂ) → ℝ) :
    List (Fin m → ℂ) → (Fin m → ℂ) → ℝ
  | [], currentSum => p currentSum
  | c :: coeffs, currentSum =>
      (binarySignAverage p coeffs (fun i => currentSum i + c i) +
        binarySignAverage p coeffs (fun i => currentSum i - c i)) / 2

theorem binarySignAverage_second {m : ℕ} (coeffs : List (Fin m → ℂ))
    (currentSum : Fin m → ℂ) (i : Fin m) :
    binarySignAverage (fun x => Complex.normSq (x i)) coeffs currentSum =
      signSecondMoment (currentSum i) (signEnergy coeffs i) := by
  induction coeffs generalizing currentSum with
  | nil => simp [binarySignAverage, signSecondMoment, signEnergy]
  | cons c coeffs ih =>
    rw [binarySignAverage, ih, ih]
    have h := signSecondMoment_average (currentSum i) (c i)
      (Complex.normSq (c i) + signEnergy coeffs i)
    simp only [add_sub_cancel_left] at h
    change _ = signSecondMoment (currentSum i) (Complex.normSq (c i) + signEnergy coeffs i)
    linarith

theorem binarySignAverage_fourth {m : ℕ} (coeffs : List (Fin m → ℂ))
    (currentSum : Fin m → ℂ) (i : Fin m) :
    binarySignAverage (fun x => (Complex.normSq (x i)) ^ 2) coeffs currentSum =
      signFourthMoment (currentSum i) (signEnergy coeffs i) (signSquareSum coeffs i)
        (signFourthSum coeffs i) := by
  induction coeffs generalizing currentSum with
  | nil => simp [binarySignAverage, signFourthMoment, signEnergy, signSquareSum, signFourthSum]
  | cons c coeffs ih =>
    rw [binarySignAverage, ih, ih]
    have h := signFourthMoment_average (currentSum i) (c i)
      (Complex.normSq (c i) + signEnergy coeffs i)
      ((c i) ^ 2 + signSquareSum coeffs i)
      ((Complex.normSq (c i)) ^ 2 + signFourthSum coeffs i)
    simp only [add_sub_cancel_left] at h
    change _ = signFourthMoment (currentSum i) (Complex.normSq (c i) + signEnergy coeffs i)
      ((c i) ^ 2 + signSquareSum coeffs i) ((Complex.normSq (c i)) ^ 2 + signFourthSum coeffs i)
    linarith

theorem binarySignAverage_mul {m : ℕ} (p : (Fin m → ℂ) → ℝ) (a : ℝ)
    (coeffs : List (Fin m → ℂ)) (currentSum : Fin m → ℂ) :
    binarySignAverage (fun x => a * p x) coeffs currentSum =
      a * binarySignAverage p coeffs currentSum := by
  induction coeffs generalizing currentSum with
  | nil => rfl
  | cons c coeffs ih => simp only [binarySignAverage, ih]; ring

theorem binarySignAverage_normalized_second {m : ℕ} (coeffs : List (Fin m → ℂ))
    (i : Fin m) (hN : 0 < signEnergy coeffs i) :
    binarySignAverage (fun x => Complex.normSq (x i) / signEnergy coeffs i) coeffs (fun _ => 0) = 1 := by
  have hf : (fun x : Fin m → ℂ => Complex.normSq (x i) / signEnergy coeffs i) =
      fun x => (1 / signEnergy coeffs i) * Complex.normSq (x i) := by funext x; ring
  rw [hf, binarySignAverage_mul, binarySignAverage_second]
  simp [signSecondMoment, hN.ne']

theorem binarySignAverage_normalized_fourth_le {m : ℕ} (coeffs : List (Fin m → ℂ))
    (i : Fin m) (hN : 0 < signEnergy coeffs i) :
    binarySignAverage (fun x => (Complex.normSq (x i) / signEnergy coeffs i) ^ 2)
      coeffs (fun _ => 0) ≤ 3 := by
  have hf : (fun x : Fin m → ℂ => (Complex.normSq (x i) / signEnergy coeffs i) ^ 2) =
      fun x => (1 / (signEnergy coeffs i) ^ 2) * (Complex.normSq (x i)) ^ 2 := by
    funext x
    ring
  have hfour : signFourthMoment 0 (signEnergy coeffs i) (signSquareSum coeffs i)
      (signFourthSum coeffs i) ≤ 3 * (signEnergy coeffs i) ^ 2 := by
    simp only [signFourthMoment, map_zero, zero_mul, mul_zero, add_zero, zero_add,
      star_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.zero_re]
    have hT := signSquareSum_normSq_le_energy_square coeffs i
    have hU := signFourthSum_nonneg coeffs i
    linarith
  rw [hf, binarySignAverage_mul, binarySignAverage_fourth]
  calc
    _ ≤ (1 / (signEnergy coeffs i) ^ 2) * (3 * (signEnergy coeffs i) ^ 2) :=
      mul_le_mul_of_nonneg_left hfour (by positivity)
    _ = _ := by field_simp [hN.ne']

theorem exists_two_sign_products {m : ℕ} (γ : Fin m → ℝ)
    (left right : List (Fin m → ℂ)) (hγ : ∀ i, 0 ≤ γ i)
    (hL : ∀ i, 0 < signEnergy left i) (hR : ∀ i, 0 < signEnergy right i) :
    ∃ (leftSigns rightSigns : List Bool), leftSigns.length = left.length ∧
      rightSigns.length = right.length ∧
      (∑ i, γ i) / 25 ≤ ∑ i, if
        signEnergy left i * signEnergy right i / 16 ≤
          Complex.normSq (signedFormSum leftSigns left i) * Complex.normSq (signedFormSum rightSigns right i)
        then γ i else 0 := by
  obtain ⟨ls, rs, hlenL, hlenR, hweight⟩ := exists_two_weighted_signs γ left right hγ hL hR
  refine ⟨ls, rs, hlenL, hlenR, hweight.trans ?_⟩
  apply Finset.sum_le_sum
  intro i hi
  by_cases hgood :
      ((1 / 4 : ℝ) ≤ Complex.normSq (signedFormSum ls left i) / signEnergy left i) ∧
      ((1 / 4 : ℝ) ≤ Complex.normSq (signedFormSum rs right i) / signEnergy right i)
  · have hl := (le_div_iff₀ (hL i)).mp hgood.1
    have hr := (le_div_iff₀ (hR i)).mp hgood.2
    have hp := mul_le_mul hl hr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (hR i).le)
      (Complex.normSq_nonneg _)
    have hprod : signEnergy left i * signEnergy right i / 16 ≤
        Complex.normSq (signedFormSum ls left i) * Complex.normSq (signedFormSum rs right i) := by
      nlinarith
    simp only [hgood, hprod, ite_true]
    exact le_rfl
  · simp only [hgood, ite_false]
    split
    · exact hγ i
    · exact le_rfl

open scoped Matrix.Norms.L2Operator

def leftSignCoefficients {n : ℕ} (W : CMatrix n) : List (Fin n → ℂ) :=
  List.ofFn (fun j : Fin n => fun i => W i j)

def rightSignCoefficients {n : ℕ} (X : CMatrix n) : List (Fin n → ℂ) :=
  List.ofFn (fun j : Fin n => fun i => X j i)

theorem leftSignEnergy_eq {n : ℕ} (W : CMatrix n) (i : Fin n) :
    signEnergy (leftSignCoefficients W) i = ∑ j, ‖W i j‖ ^ 2 := by
  simp [signEnergy, leftSignCoefficients, List.sum_ofFn, Complex.normSq_eq_norm_sq]

theorem rightSignEnergy_eq {n : ℕ} (X : CMatrix n) (i : Fin n) :
    signEnergy (rightSignCoefficients X) i = ∑ j, ‖X j i‖ ^ 2 := by
  simp [signEnergy, rightSignCoefficients, List.sum_ofFn, Complex.normSq_eq_norm_sq]

theorem basis_sign_energies_pos {n : ℕ} (X W : CMatrix n) (hWX : W * X = 1) (i : Fin n) :
    0 < signEnergy (leftSignCoefficients W) i ∧ 0 < signEnergy (rightSignCoefficients X) i := by
  have hl0 : (0 : ℝ) ≤ signEnergy (leftSignCoefficients W) i := by
    rw [leftSignEnergy_eq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr0 : (0 : ℝ) ≤ signEnergy (rightSignCoefficients X) i := by
    rw [rightSignEnergy_eq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hproj := one_le_basisProjector_norm X W hWX i
  have hproduct : (0 : ℝ) < signEnergy (leftSignCoefficients W) i *
      signEnergy (rightSignCoefficients X) i := by
    rw [leftSignEnergy_eq, rightSignEnergy_eq, mul_comm, ← basisProjector_square_norm]
    nlinarith [norm_nonneg (basisProjector X W i)]
  exact (mul_pos_iff.mp hproduct).resolve_right (fun h => not_lt_of_ge hl0 h.1)

theorem exists_basis_sign_products {n : ℕ} (X W : CMatrix n) (hWX : W * X = 1)
    (γ : Fin n → ℝ) (hγ : ∀ i, 0 ≤ γ i) :
    ∃ (ls rs : List Bool), ls.length = n ∧ rs.length = n ∧
      (∑ i, γ i) / 25 ≤ ∑ i, if ‖basisProjector X W i‖ ^ 2 / 16 ≤
        Complex.normSq (signedFormSum ls (leftSignCoefficients W) i) *
          Complex.normSq (signedFormSum rs (rightSignCoefficients X) i) then γ i else 0 := by
  obtain ⟨ls, rs, hlenL, hlenR, hweight⟩ := exists_two_sign_products γ
    (leftSignCoefficients W) (rightSignCoefficients X) hγ
    (fun i => (basis_sign_energies_pos X W hWX i).1)
    (fun i => (basis_sign_energies_pos X W hWX i).2)
  refine ⟨ls, rs, by simpa [leftSignCoefficients] using hlenL,
    by simpa [rightSignCoefficients] using hlenR, ?_⟩
  simpa only [leftSignEnergy_eq, rightSignEnergy_eq, basisProjector_square_norm, mul_comm] using hweight

def listSignVector {n : ℕ} (signs : List Bool) : Fin n → ℂ :=
  fun j => if signs[j.val]?.getD true then 1 else -1

theorem listSignVector_entry {n : ℕ} (signs : List Bool) (j : Fin n) :
    listSignVector signs j = 1 ∨ listSignVector signs j = -1 := by
  unfold listSignVector
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem listSignVector_star {n : ℕ} (signs : List Bool) (j : Fin n) :
    star (listSignVector signs j) = listSignVector signs j := by
  rcases listSignVector_entry signs j with h | h <;> simp [h]

theorem signList_eq_ofFn {n : ℕ} (signs : List Bool) (hlen : signs.length = n) :
    List.ofFn (fun j : Fin n => signs[j.val]?.getD true) = signs := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hri
    simp only [List.getElem_ofFn, List.getElem?_eq_getElem hri, Option.getD_some]

theorem signs_zipWith_ofFn {α β γ : Type*} {n : ℕ} (f : α → β → γ)
    (a : Fin n → α) (b : Fin n → β) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn (fun j => f (a j) (b j)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hri
    simp

theorem signedFormSum_ofFn {m n : ℕ} (signs : List Bool) (hlen : signs.length = n)
    (coeffs : Fin n → Fin m → ℂ) (i : Fin m) :
    signedFormSum signs (List.ofFn coeffs) i = ∑ j, listSignVector signs j * coeffs j i := by
  unfold signedFormSum
  rw [← signList_eq_ofFn signs hlen]
  simp [signs_zipWith_ofFn, List.sum_ofFn, listSignVector]

noncomputable def signDirection {n : ℕ} (signs : List Bool) : Fin n → ℂ :=
  fun j => listSignVector signs j / (n : ℂ)

theorem signDirection_entry {n : ℕ} (signs : List Bool) (j : Fin n) :
    signDirection signs j = 1 / (n : ℂ) ∨ signDirection signs j = -(1 / (n : ℂ)) := by
  rcases listSignVector_entry signs j with h | h
  · exact Or.inl (by simp [signDirection, h])
  · exact Or.inr (by simp only [signDirection, h]; ring)

noncomputable def projectorOverlap {n : ℕ} (P : CMatrix n) (u v : Fin n → ℂ) : ℂ :=
  ∑ r, ∑ c, star (v r) * P r c * u c

theorem basisProjector_overlap_factor {n : ℕ} (X W : CMatrix n) (i : Fin n) (u v : Fin n → ℂ) :
    projectorOverlap (basisProjector X W i) u v =
      (∑ r, star (v r) * X r i) * (∑ c, W i c * u c) := by
  simp only [projectorOverlap, basisProjector_apply]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro c hc
  ring

theorem signDirection_basis_overlap {n : ℕ} (X W : CMatrix n) (i : Fin n)
    (ls rs : List Bool) (hlenL : ls.length = n) (hlenR : rs.length = n) :
    projectorOverlap (basisProjector X W i) (signDirection ls) (signDirection rs) =
      (signedFormSum rs (rightSignCoefficients X) i / (n : ℂ)) *
        (signedFormSum ls (leftSignCoefficients W) i / (n : ℂ)) := by
  rw [basisProjector_overlap_factor]
  simp only [rightSignCoefficients, leftSignCoefficients,
    signedFormSum_ofFn rs hlenR, signedFormSum_ofFn ls hlenL]
  have hr : (∑ r, star (signDirection rs r) * X r i) =
      (∑ r, listSignVector rs r * X r i) / (n : ℂ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [signDirection, star_div₀, star_natCast, listSignVector_star,
      div_mul_eq_mul_div]
  have hl : (∑ c, W i c * signDirection ls c) =
      (∑ c, listSignVector ls c * W i c) / (n : ℂ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c hc
    simp only [signDirection]
    ring
  rw [hr, hl]

theorem signDirection_basis_overlap_square {n : ℕ} (X W : CMatrix n) (i : Fin n)
    (ls rs : List Bool) (hlenL : ls.length = n) (hlenR : rs.length = n) :
    ‖projectorOverlap (basisProjector X W i) (signDirection ls) (signDirection rs)‖ ^ 2 =
      Complex.normSq (signedFormSum ls (leftSignCoefficients W) i) *
        Complex.normSq (signedFormSum rs (rightSignCoefficients X) i) / (n : ℝ) ^ 4 := by
  rw [← Complex.normSq_eq_norm_sq, signDirection_basis_overlap X W i ls rs hlenL hlenR]
  simp only [map_mul, Complex.normSq_div, Complex.normSq_natCast]
  ring

theorem signDirection_overlap_lower {n : ℕ} (hn : 1 ≤ n) (X W : CMatrix n) (i : Fin n)
    (ls rs : List Bool) (hlenL : ls.length = n) (hlenR : rs.length = n)
    (hp : ‖basisProjector X W i‖ ^ 2 / 16 ≤
      Complex.normSq (signedFormSum ls (leftSignCoefficients W) i) *
        Complex.normSq (signedFormSum rs (rightSignCoefficients X) i)) :
    ‖basisProjector X W i‖ / (4 * (n : ℝ) ^ 2) ≤
      ‖projectorOverlap (basisProjector X W i) (signDirection ls) (signDirection rs)‖ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  apply (sq_le_sq₀ (div_nonneg (norm_nonneg _) (by positivity)) (norm_nonneg _)).mp
  calc
    (‖basisProjector X W i‖ / (4 * (n : ℝ) ^ 2)) ^ 2 =
        (‖basisProjector X W i‖ ^ 2 / 16) / (n : ℝ) ^ 4 := by ring
    _ ≤ (Complex.normSq (signedFormSum ls (leftSignCoefficients W) i) *
        Complex.normSq (signedFormSum rs (rightSignCoefficients X) i)) / (n : ℝ) ^ 4 :=
      div_le_div_of_nonneg_right hp (by positivity)
    _ = _ := (signDirection_basis_overlap_square X W i ls rs hlenL hlenR).symm

theorem signDirection_norm_square {n : ℕ} (hn : 1 ≤ n) (signs : List Bool) :
    ‖(WithLp.toLp 2 (signDirection signs) : EuclideanSpace ℂ (Fin n))‖ ^ 2 = 1 / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hnorm : ∀ j : Fin n, ‖listSignVector signs j‖ = 1 := by
    intro j
    rcases listSignVector_entry signs j with h | h <;> simp [h]
  have hnC : ‖(n : ℂ)‖ = (n : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg n)]
  simp only [EuclideanSpace.norm_sq_eq, signDirection, norm_div,
    hnorm, hnC, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hnR.ne']

theorem signDirection_norm_le_one {n : ℕ} (hn : 1 ≤ n) (signs : List Bool) :
    ‖(WithLp.toLp 2 (signDirection signs) : EuclideanSpace ℂ (Fin n))‖ ≤ 1 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := signDirection_norm_square hn signs
  have hdiv : (1 : ℝ) / n ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < n)).mpr hnR
  nlinarith [sq_nonneg (‖(WithLp.toLp 2 (signDirection signs) : EuclideanSpace ℂ (Fin n))‖ - 1)]

/-- Mathematical first conclusion of Lemma 2.2, for any supplied inverse basis.
The O(n²) operation count and the observed-vector accuracy conclusion are not
part of this theorem. No normalization of the basis columns is needed. -/
theorem simultaneous_basis_sign_directions {n : ℕ} (hn : 1 ≤ n) (X W : CMatrix n)
    (hWX : W * X = 1) (γ : Fin n → ℝ) (hγ : ∀ i, 0 ≤ γ i) :
    ∃ (u v : Fin n → ℂ),
      (∀ j, u j = 1 / (n : ℂ) ∨ u j = -(1 / (n : ℂ))) ∧
      (∀ j, v j = 1 / (n : ℂ) ∨ v j = -(1 / (n : ℂ))) ∧
      ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin n))‖ ≤ 1 ∧
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ≤ 1 ∧
      (∑ i, γ i) / 25 ≤ ∑ i, if ‖basisProjector X W i‖ / (4 * (n : ℝ) ^ 2) ≤
        ‖projectorOverlap (basisProjector X W i) u v‖ then γ i else 0 := by
  obtain ⟨ls, rs, hlenL, hlenR, hweight⟩ := exists_basis_sign_products X W hWX γ hγ
  refine ⟨signDirection ls, signDirection rs, fun j => signDirection_entry ls j,
    fun j => signDirection_entry rs j, signDirection_norm_le_one hn ls,
    signDirection_norm_le_one hn rs, hweight.trans ?_⟩
  apply Finset.sum_le_sum
  intro i hi
  by_cases hp : ‖basisProjector X W i‖ ^ 2 / 16 ≤
      Complex.normSq (signedFormSum ls (leftSignCoefficients W) i) *
        Complex.normSq (signedFormSum rs (rightSignCoefficients X) i)
  · have h := signDirection_overlap_lower hn X W i ls rs hlenL hlenR hp
    simp only [hp, h, ite_true]
    exact le_rfl
  · simp only [hp, ite_false]
    split
    · exact hγ i
    · exact le_rfl

/-! Observed-vector signs, individual phases and dyadic normalization. -/

theorem exists_least_squared_dyadic (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, n ≤ (2 ^ k) ^ 2 ∧ (∀ j < k, (2 ^ j) ^ 2 < n) ∧ 2 ^ k ≤ 2 * n := by
  have hex : ∃ k : ℕ, n ≤ (2 ^ k) ^ 2 := by
    refine ⟨n, ?_⟩
    have h := n.lt_two_pow_self
    have hp := Nat.two_pow_pos n
    nlinarith
  let k := Nat.find hex
  have hk : n ≤ (2 ^ k) ^ 2 := Nat.find_spec hex
  have hmin : ∀ j < k, (2 ^ j) ^ 2 < n := by
    intro j hj
    exact lt_of_not_ge (Nat.find_min hex hj)
  refine ⟨k, hk, hmin, ?_⟩
  by_cases hk0 : k = 0
  · simp only [hk0, pow_zero]
    omega
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hsmall := hmin j (by omega)
    have hp := Nat.two_pow_pos j
    rw [hj, pow_succ]
    nlinarith

theorem sign_accuracy_margins (n : ℕ) (hn : 1 ≤ n) (s : ℝ)
    (_hs : 0 < s) (hsupper : s ≤ 2 * (n : ℝ)) :
    0 ≤ (1 / (100 * (n : ℝ) ^ 2) : ℝ) ∧
      (1 / (100 * (n : ℝ) ^ 2) : ℝ) ≤ 1 / 100 ∧
      s * (1 / (100 * (n : ℝ) ^ 2) : ℝ) ≤ 1 / 50 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hden : (0 : ℝ) < 100 * (n : ℝ) ^ 2 := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · apply (div_le_iff₀ hden).mpr
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  · rw [mul_one_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith [sq_nonneg ((n : ℝ) - 1)]

theorem sign_overlap_margin (s ε : ℝ) (hs : 0 < s) (_hε : 0 ≤ ε)
    (hεsmall : ε ≤ 1 / 100) (hscale : s * ε ≤ 1 / 50) :
    (1 / (16 * s) : ℝ) ≤ (1 - ε) / (4 * s) - ε / 2 := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * s)).mpr
  have heq : ((1 - ε) / (4 * s) - ε / 2) * (16 * s) = 4 * (1 - ε) - 8 * (s * ε) := by
    field_simp [hs.ne']
    ring
  rw [heq]
  linarith

theorem near_phase_unit_norm_lower {n : ℕ} (observed actual : EuclideanSpace ℂ (Fin n))
    (θ : ℂ) (ε : ℝ) (hactual : ‖actual‖ = 1) (hθ : ‖θ‖ = 1)
    (hclose : ‖observed - θ • actual‖ ≤ ε) : 1 - ε ≤ ‖observed‖ := by
  have hphase : ‖θ • actual‖ = 1 := by rw [norm_smul, hθ, hactual]; ring
  have h := norm_sub_norm_le (θ • actual) observed
  rw [hphase, norm_sub_rev] at h
  linarith

theorem near_phase_overlap_lower {n : ℕ} (observed actual u : EuclideanSpace ℂ (Fin n))
    (θ : ℂ) (s ε : ℝ) (hs : 0 < s) (hε : 0 ≤ ε)
    (hεsmall : ε ≤ 1 / 100) (hscale : s * ε ≤ 1 / 50)
    (hactual : ‖actual‖ = 1) (hθ : ‖θ‖ = 1) (hu : ‖u‖ ≤ 1 / 2)
    (hclose : ‖observed - θ • actual‖ ≤ ε)
    (hobserved : ‖observed‖ / (4 * s) ≤ ‖inner ℂ observed u‖) :
    (1 / (16 * s) : ℝ) ≤ ‖inner ℂ actual u‖ := by
  have hphase : ‖inner ℂ (θ • actual) u‖ = ‖inner ℂ actual u‖ := by
    rw [inner_smul_left, norm_mul, starRingEnd_apply, norm_star, hθ, one_mul]
  have herr : ‖inner ℂ observed u - inner ℂ (θ • actual) u‖ ≤ ε / 2 := by
    rw [← inner_sub_left]
    calc
      _ ≤ ‖observed - θ • actual‖ * ‖u‖ := norm_inner_le_norm _ _
      _ ≤ ε * (1 / 2 : ℝ) := mul_le_mul hclose hu (norm_nonneg _) hε
      _ = _ := by ring
  have hdiff := norm_sub_norm_le (inner ℂ observed u) (inner ℂ (θ • actual) u)
  rw [hphase] at hdiff
  have hnorm := near_phase_unit_norm_lower observed actual θ ε hactual hθ hclose
  have hscore : (1 - ε) / (4 * s) ≤ ‖inner ℂ observed u‖ :=
    (div_le_div_of_nonneg_right hnorm (by positivity)).trans hobserved
  have hmargin := sign_overlap_margin s ε hs hε hεsmall hscale
  linarith

noncomputable def scaledListSignDirection {n : ℕ} (signs : List Bool) (d : ℝ) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun j => listSignVector signs j / (d : ℂ))

theorem scaledListSignDirection_entry {n : ℕ} (signs : List Bool) (d : ℝ) (j : Fin n) :
    scaledListSignDirection signs d j = 1 / (d : ℂ) ∨
      scaledListSignDirection signs d j = -(1 / (d : ℂ)) := by
  rcases listSignVector_entry signs j with h | h
  · exact Or.inl (by simp [scaledListSignDirection, h])
  · apply Or.inr
    simp only [scaledListSignDirection, PiLp.toLp_apply, h]
    ring

theorem scaledListSignDirection_norm_square {n : ℕ} (signs : List Bool) (d : ℝ) (hd : 0 < d) :
    ‖(scaledListSignDirection signs d : EuclideanSpace ℂ (Fin n))‖ ^ 2 = (n : ℝ) / d ^ 2 := by
  have hnorm : ∀ j : Fin n, ‖listSignVector signs j‖ = 1 := by
    intro j
    rcases listSignVector_entry signs j with h | h <;> simp [h]
  have hdC : ‖(d : ℂ)‖ = d := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  simp only [scaledListSignDirection, EuclideanSpace.norm_sq_eq, norm_div, hnorm, hdC,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem scaledListSignDirection_norm_le_half {n : ℕ} (signs : List Bool) (s : ℝ)
    (hs : 0 < s) (hcover : (n : ℝ) ≤ s ^ 2) :
    ‖(scaledListSignDirection signs (2 * s) : EuclideanSpace ℂ (Fin n))‖ ≤ 1 / 2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
  rw [scaledListSignDirection_norm_square signs (2 * s) (by positivity)]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 * s) ^ 2)).mpr
  nlinarith

def observedSignCoefficients {m n : ℕ} (observed : Fin m → EuclideanSpace ℂ (Fin n)) :
    List (Fin m → ℂ) := List.ofFn (fun j : Fin n => fun i => star (observed i j))

theorem observedSignEnergy_eq {m n : ℕ} (observed : Fin m → EuclideanSpace ℂ (Fin n)) (i : Fin m) :
    signEnergy (observedSignCoefficients observed) i = ‖observed i‖ ^ 2 := by
  simp [signEnergy, observedSignCoefficients, List.sum_ofFn,
    Complex.normSq_eq_norm_sq, EuclideanSpace.norm_sq_eq]

theorem observed_sign_inner {m n : ℕ} (observed : Fin m → EuclideanSpace ℂ (Fin n))
    (i : Fin m) (signs : List Bool) (hlen : signs.length = n) (d : ℝ) :
    inner ℂ (observed i) (scaledListSignDirection signs d) =
      signedFormSum signs (observedSignCoefficients observed) i / (d : ℂ) := by
  simp only [observedSignCoefficients, signedFormSum_ofFn signs hlen]
  simp only [scaledListSignDirection, PiLp.inner_apply, RCLike.inner_apply]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [starRingEnd_apply]
  ring

theorem observed_sign_inner_square {m n : ℕ} (observed : Fin m → EuclideanSpace ℂ (Fin n))
    (i : Fin m) (signs : List Bool) (hlen : signs.length = n) (s : ℝ) :
    ‖inner ℂ (observed i) (scaledListSignDirection signs (2 * s))‖ ^ 2 =
      Complex.normSq (signedFormSum signs (observedSignCoefficients observed) i) / (4 * s ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, observed_sign_inner observed i signs hlen (2 * s), Complex.normSq_div]
  simp only [Complex.normSq_ofReal]
  ring

theorem observed_sign_inner_lower {m n : ℕ} (observed : Fin m → EuclideanSpace ℂ (Fin n))
    (i : Fin m) (signs : List Bool) (hlen : signs.length = n) (s : ℝ) (hs : 0 < s)
    (hN : 0 < signEnergy (observedSignCoefficients observed) i)
    (hgood : (1 / 4 : ℝ) ≤
      Complex.normSq (signedFormSum signs (observedSignCoefficients observed) i) /
        signEnergy (observedSignCoefficients observed) i) :
    ‖observed i‖ / (4 * s) ≤ ‖inner ℂ (observed i) (scaledListSignDirection signs (2 * s))‖ := by
  have hscore := (le_div_iff₀ hN).mp hgood
  rw [observedSignEnergy_eq] at hscore
  apply (sq_le_sq₀ (div_nonneg (norm_nonneg _) (by positivity)) (norm_nonneg _)).mp
  calc
    (‖observed i‖ / (4 * s)) ^ 2 = (‖observed i‖ ^ 2 / 4) / (4 * s ^ 2) := by ring
    _ ≤ Complex.normSq (signedFormSum signs (observedSignCoefficients observed) i) / (4 * s ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := (observed_sign_inner_square observed i signs hlen s).symm

theorem observed_sign_energy_pos_from_phase {m n : ℕ}
    (observed : Fin m → EuclideanSpace ℂ (Fin n)) (i : Fin m)
    (actual : EuclideanSpace ℂ (Fin n)) (θ : ℂ) (ε : ℝ)
    (hactual : ‖actual‖ = 1) (hθ : ‖θ‖ = 1)
    (hclose : ‖observed i - θ • actual‖ ≤ ε) (hε : ε < 1) :
    0 < signEnergy (observedSignCoefficients observed) i := by
  rw [observedSignEnergy_eq]
  have h := near_phase_unit_norm_lower (observed i) actual θ ε hactual hθ hclose
  have hp : 0 < ‖observed i‖ := by linarith
  exact pow_pos hp 2

theorem observed_sign_actual_overlap {m n : ℕ} (hn : 1 ≤ n)
    (observed : Fin m → EuclideanSpace ℂ (Fin n)) (i : Fin m)
    (actual : EuclideanSpace ℂ (Fin n)) (θ : ℂ) (s : ℝ)
    (hs : 0 < s) (hcover : (n : ℝ) ≤ s ^ 2) (hsupper : s ≤ 2 * (n : ℝ))
    (hactual : ‖actual‖ = 1) (hθ : ‖θ‖ = 1)
    (hclose : ‖observed i - θ • actual‖ ≤ 1 / (100 * (n : ℝ) ^ 2))
    (signs : List Bool) (hlen : signs.length = n)
    (hgood : (1 / 4 : ℝ) ≤
      Complex.normSq (signedFormSum signs (observedSignCoefficients observed) i) /
        signEnergy (observedSignCoefficients observed) i) :
    (1 / (16 * s) : ℝ) ≤ ‖inner ℂ actual (scaledListSignDirection signs (2 * s))‖ := by
  have hε := sign_accuracy_margins n hn s hs hsupper
  have hN := observed_sign_energy_pos_from_phase observed i actual θ _ hactual hθ hclose (by linarith [hε.2.1])
  exact near_phase_overlap_lower (observed i) actual (scaledListSignDirection signs (2 * s)) θ s _
    hs hε.1 hε.2.1 hε.2.2 hactual hθ
    (scaledListSignDirection_norm_le_half signs s hs hcover) hclose
    (observed_sign_inner_lower observed i signs hlen s hs hN hgood)

/-- The output directions depend only on the observations: the same pair works
for every admissible pair of true unit-vector families and individual phases.
The data-energy assumptions follow from any such family at the source accuracy. -/
theorem exists_observed_sign_directions {m n : ℕ} (hn : 1 ≤ n)
    (left right : Fin m → EuclideanSpace ℂ (Fin n))
    (hL : ∀ i, 0 < signEnergy (observedSignCoefficients left) i)
    (hR : ∀ i, 0 < signEnergy (observedSignCoefficients right) i)
    (s : ℝ) (hs : 0 < s) (hcover : (n : ℝ) ≤ s ^ 2) (hsupper : s ≤ 2 * (n : ℝ)) :
    ∃ (u v : EuclideanSpace ℂ (Fin n)),
      (∀ j, u j = 1 / ((2 * s : ℝ) : ℂ) ∨ u j = -(1 / ((2 * s : ℝ) : ℂ))) ∧
      (∀ j, v j = 1 / ((2 * s : ℝ) : ℂ) ∨ v j = -(1 / ((2 * s : ℝ) : ℂ))) ∧
      ‖u‖ ≤ 1 / 2 ∧ ‖v‖ ≤ 1 / 2 ∧
      ∀ (actualL actualR : Fin m → EuclideanSpace ℂ (Fin n)),
        (∀ i, ‖actualL i‖ = 1) → (∀ i, ‖actualR i‖ = 1) →
        (∀ i, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖left i - θ • actualL i‖ ≤ 1 / (100 * (n : ℝ) ^ 2)) →
        (∀ i, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖right i - θ • actualR i‖ ≤ 1 / (100 * (n : ℝ) ^ 2)) →
        (m : ℝ) / 25 ≤ ∑ i, if
          ((1 / (16 * s) : ℝ) ≤ ‖inner ℂ (actualL i) u‖) ∧
          ((1 / (16 * s) : ℝ) ≤ ‖inner ℂ (actualR i) v‖) then (1 : ℝ) else 0 := by
  obtain ⟨ls, rs, hlenL, hlenR, hweight⟩ := exists_two_weighted_signs (fun _ : Fin m => (1 : ℝ))
    (observedSignCoefficients left) (observedSignCoefficients right) (fun _ => by norm_num) hL hR
  have hlenL' : ls.length = n := by simpa [observedSignCoefficients] using hlenL
  have hlenR' : rs.length = n := by simpa [observedSignCoefficients] using hlenR
  refine ⟨scaledListSignDirection ls (2 * s), scaledListSignDirection rs (2 * s),
    fun j => scaledListSignDirection_entry ls (2 * s) j,
    fun j => scaledListSignDirection_entry rs (2 * s) j,
    scaledListSignDirection_norm_le_half ls s hs hcover,
    scaledListSignDirection_norm_le_half rs s hs hcover, ?_⟩
  intro actualL actualR hunitL hunitR hphaseL hphaseR
  have hcount : (m : ℝ) / 25 ≤ ∑ i, if
      ((1 / 4 : ℝ) ≤ Complex.normSq (signedFormSum ls (observedSignCoefficients left) i) /
        signEnergy (observedSignCoefficients left) i) ∧
      ((1 / 4 : ℝ) ≤ Complex.normSq (signedFormSum rs (observedSignCoefficients right) i) /
        signEnergy (observedSignCoefficients right) i) then (1 : ℝ) else 0 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using hweight
  apply hcount.trans
  apply Finset.sum_le_sum
  intro i hi
  by_cases hgood :
      ((1 / 4 : ℝ) ≤ Complex.normSq (signedFormSum ls (observedSignCoefficients left) i) /
        signEnergy (observedSignCoefficients left) i) ∧
      ((1 / 4 : ℝ) ≤ Complex.normSq (signedFormSum rs (observedSignCoefficients right) i) /
        signEnergy (observedSignCoefficients right) i)
  · obtain ⟨θL, hθL, hcloseL⟩ := hphaseL i
    obtain ⟨θR, hθR, hcloseR⟩ := hphaseR i
    have hgL := observed_sign_actual_overlap hn left i (actualL i) θL s hs hcover hsupper
      (hunitL i) hθL hcloseL ls hlenL' hgood.1
    have hgR := observed_sign_actual_overlap hn right i (actualR i) θR s hs hcover hsupper
      (hunitR i) hθR hcloseR rs hlenR' hgood.2
    simp only [hgood, hgL, hgR, and_self, ite_true]
    exact le_rfl
  · simp only [hgood, ite_false]
    split <;> norm_num

/-- Mathematical observed-vector conclusion of Lemma 2.2, including the least
dyadic normalizer. No O(nm) implementation or instruction-count theorem is asserted. -/
theorem simultaneous_observed_sign_directions {m n : ℕ} (hn : 1 ≤ n)
    (left right actualL actualR : Fin m → EuclideanSpace ℂ (Fin n))
    (hunitL : ∀ i, ‖actualL i‖ = 1) (hunitR : ∀ i, ‖actualR i‖ = 1)
    (hphaseL : ∀ i, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖left i - θ • actualL i‖ ≤ 1 / (100 * (n : ℝ) ^ 2))
    (hphaseR : ∀ i, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖right i - θ • actualR i‖ ≤ 1 / (100 * (n : ℝ) ^ 2)) :
    ∃ (k : ℕ) (u v : EuclideanSpace ℂ (Fin n)),
      n ≤ (2 ^ k) ^ 2 ∧ (∀ j < k, (2 ^ j) ^ 2 < n) ∧
      (∀ j, u j = 1 / ((2 * ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ) ∨
        u j = -(1 / ((2 * ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ))) ∧
      (∀ j, v j = 1 / ((2 * ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ) ∨
        v j = -(1 / ((2 * ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ))) ∧
      ‖u‖ ≤ 1 / 2 ∧ ‖v‖ ≤ 1 / 2 ∧
      (m : ℝ) / 25 ≤ ∑ i, if
        ((1 / (16 * ((2 ^ k : ℕ) : ℝ)) : ℝ) ≤ ‖inner ℂ (actualL i) u‖) ∧
        ((1 / (16 * ((2 ^ k : ℕ) : ℝ)) : ℝ) ≤ ‖inner ℂ (actualR i) v‖) then (1 : ℝ) else 0 := by
  obtain ⟨k, hcoverN, hminimal, hsupperN⟩ := exists_least_squared_dyadic n hn
  let s : ℝ := (2 ^ k : ℕ)
  have hs : 0 < s := by dsimp [s]; exact_mod_cast Nat.two_pow_pos k
  have hcover : (n : ℝ) ≤ s ^ 2 := by dsimp [s]; exact_mod_cast hcoverN
  have hsupper : s ≤ 2 * (n : ℝ) := by dsimp [s]; exact_mod_cast hsupperN
  have hε := sign_accuracy_margins n hn s hs hsupper
  have hL : ∀ i, 0 < signEnergy (observedSignCoefficients left) i := by
    intro i
    obtain ⟨θ, hθ, hclose⟩ := hphaseL i
    exact observed_sign_energy_pos_from_phase left i (actualL i) θ _ (hunitL i) hθ hclose (by linarith [hε.2.1])
  have hR : ∀ i, 0 < signEnergy (observedSignCoefficients right) i := by
    intro i
    obtain ⟨θ, hθ, hclose⟩ := hphaseR i
    exact observed_sign_energy_pos_from_phase right i (actualR i) θ _ (hunitR i) hθ hclose (by linarith [hε.2.1])
  obtain ⟨u, v, hentryU, hentryV, hnormU, hnormV, hall⟩ :=
    exists_observed_sign_directions hn left right hL hR s hs hcover hsupper
  exact ⟨k, u, v, hcoverN, hminimal, hentryU, hentryV, hnormU, hnormV,
    hall actualL actualR hunitL hunitR hphaseL hphaseR⟩

/-! Verified field-expression compiler and weighted sign-score program. -/

inductive FieldOp where
  | add | sub | mul | div
  deriving DecidableEq

inductive FieldExpr where
  | lit (q : ℚ)
  | reg (r : ℕ)
  | binary (op : FieldOp) (left right : FieldExpr)

def FieldExpr.size : FieldExpr → ℕ
  | .lit _ => 1
  | .reg _ => 1
  | .binary _ a b => a.size + b.size + 1

theorem FieldExpr.size_pos (e : FieldExpr) : 0 < e.size := by
  cases e <;> simp [FieldExpr.size]

def FieldExpr.variableBound : FieldExpr → ℕ
  | .lit _ => 0
  | .reg r => r + 1
  | .binary _ a b => max a.variableBound b.variableBound

noncomputable def fieldOpValue (op : FieldOp) (a b : ℝ) : Option ℝ :=
  match op with
  | .add => some (a + b)
  | .sub => some (a - b)
  | .mul => some (a * b)
  | .div => if b = 0 then none else some (a / b)

noncomputable def FieldExpr.value : FieldExpr → (ℕ → ℝ) → Option ℝ
  | .lit q, _ => some q
  | .reg r, inputs => some (inputs r)
  | .binary op a b, inputs => do
      let x ← a.value inputs
      let y ← b.value inputs
      fieldOpValue op x y

/-- Reference stack evaluator. It changes only fresh real registers; its guarded
division behavior agrees with the existing instruction semantics. -/
noncomputable def FieldExpr.run : FieldExpr → ℕ → MachineState → Option MachineState
  | .lit q, base, s => some {s with
      pc := s.pc + 1
      registers := Function.update s.registers base (q : ℝ)}
  | .reg r, base, s => some {s with
      pc := s.pc + 1
      registers := Function.update s.registers base (s.registers r)}
  | .binary op a b, base, s => do
      let s1 ← a.run base s
      let s2 ← b.run (base + a.size) s1
      let x ← fieldOpValue op (s2.registers base) (s2.registers (base + a.size))
      some {s2 with pc := s2.pc + 1, registers := Function.update s2.registers base x}

def emitFieldOp (op : FieldOp) (dst left right next : ℕ) : Instruction :=
  match op with
  | .add => .add dst left right next
  | .sub => .sub dst left right next
  | .mul => .mul dst left right next
  | .div => .div dst left right next

/-- Compile to the already specified register machine; all jumps are absolute.
The expression and register allocation are fixed syntax, independent of inputs. -/
def FieldExpr.compile : FieldExpr → ℕ → ℕ → Program
  | .lit q, start, base => [.literal base q (start + 1)]
  | .reg r, start, base => [.copy base r (start + 1)]
  | .binary op a b, start, base =>
      a.compile start base ++ b.compile (start + a.size) (base + a.size) ++
        [emitFieldOp op base base (base + a.size) (start + a.size + b.size + 1)]

theorem FieldExpr.compile_length (e : FieldExpr) (start base : ℕ) :
    (e.compile start base).length = e.size := by
  induction e generalizing start base with
  | lit => simp [FieldExpr.compile, FieldExpr.size]
  | reg => simp [FieldExpr.compile, FieldExpr.size]
  | binary op a b ha hb => simp [FieldExpr.compile, FieldExpr.size, ha, hb, Nat.add_assoc]

theorem FieldExpr.run_pc (e : FieldExpr) (base : ℕ) (s s' : MachineState)
    (h : e.run base s = some s') : s'.pc = s.pc + e.size := by
  induction e generalizing base s s' with
  | lit q =>
    simp only [FieldExpr.run, Option.some.injEq] at h
    subst s'
    rfl
  | reg r =>
    simp only [FieldExpr.run, Option.some.injEq] at h
    subst s'
    rfl
  | binary op a b ha hb =>
    cases h1 : a.run base s with
    | none => simp [FieldExpr.run, h1] at h
    | some s1 =>
      cases h2 : b.run (base + a.size) s1 with
      | none => simp [FieldExpr.run, h1, h2] at h
      | some s2 =>
        cases hv : fieldOpValue op (s2.registers base) (s2.registers (base + a.size)) with
        | none => simp [FieldExpr.run, h1, h2, hv] at h
        | some v =>
          simp [FieldExpr.run, h1, h2, hv] at h
          subst s'
          have hp1 := ha base s s1 h1
          have hp2 := hb (base + a.size) s1 s2 h2
          simp only [FieldExpr.size]
          change s2.pc + 1 = _
          omega

theorem FieldExpr.run_preserves_below (e : FieldExpr) (base : ℕ) (s s' : MachineState)
    (h : e.run base s = some s') : ∀ j < base, s'.registers j = s.registers j := by
  induction e generalizing base s s' with
  | lit q =>
    simp only [FieldExpr.run, Option.some.injEq] at h
    subst s'
    intro j hj
    simp [Function.update, ne_of_lt hj]
  | reg r =>
    simp only [FieldExpr.run, Option.some.injEq] at h
    subst s'
    intro j hj
    simp [Function.update, ne_of_lt hj]
  | binary op a b ha hb =>
    cases h1 : a.run base s with
    | none => simp [FieldExpr.run, h1] at h
    | some s1 =>
      cases h2 : b.run (base + a.size) s1 with
      | none => simp [FieldExpr.run, h1, h2] at h
      | some s2 =>
        cases hv : fieldOpValue op (s2.registers base) (s2.registers (base + a.size)) with
        | none => simp [FieldExpr.run, h1, h2, hv] at h
        | some v =>
          simp [FieldExpr.run, h1, h2, hv] at h
          subst s'
          intro j hj
          have hj2 : j < base + a.size := by omega
          have hp1 := ha base s s1 h1 j hj
          have hp2 := hb (base + a.size) s1 s2 h2 j hj2
          simp [Function.update, ne_of_lt hj, hp1, hp2]

theorem FieldExpr.value_congr (e : FieldExpr) (leftEnv rightEnv : ℕ → ℝ)
    (h : ∀ r < e.variableBound, leftEnv r = rightEnv r) : e.value leftEnv = e.value rightEnv := by
  induction e generalizing leftEnv rightEnv with
  | lit q => rfl
  | reg r => simp [FieldExpr.value, h r (by simp [FieldExpr.variableBound])]
  | binary op a b ha hb =>
    have hleft : ∀ r < a.variableBound, leftEnv r = rightEnv r :=
      fun r hr => h r (lt_of_lt_of_le hr (le_max_left _ _))
    have hright : ∀ r < b.variableBound, leftEnv r = rightEnv r :=
      fun r hr => h r (lt_of_lt_of_le hr (le_max_right _ _))
    simp only [FieldExpr.value, ha leftEnv rightEnv hleft, hb leftEnv rightEnv hright]

/-- Full correctness including failure: with fresh scratch registers, the
reference evaluator succeeds exactly when guarded mathematical evaluation does. -/
theorem FieldExpr.value_eq_run (e : FieldExpr) (base : ℕ) (s : MachineState)
    (hfresh : e.variableBound ≤ base) :
    e.value s.registers = (e.run base s).map (fun s' => s'.registers base) := by
  induction e generalizing base s with
  | lit q => simp [FieldExpr.value, FieldExpr.run]
  | reg r => simp [FieldExpr.value, FieldExpr.run]
  | binary op a b ha hb =>
    simp only [FieldExpr.variableBound, max_le_iff] at hfresh
    cases h1 : a.run base s with
    | none =>
      have hval := ha base s hfresh.1
      simp only [h1, Option.map_none] at hval
      simp [FieldExpr.value, FieldExpr.run, h1, hval]
    | some s1 =>
      have hvalA := ha base s hfresh.1
      simp only [h1, Option.map_some] at hvalA
      have hfreshB : b.variableBound ≤ base + a.size := by omega
      have henv : b.value s1.registers = b.value s.registers := by
        apply FieldExpr.value_congr
        intro r hr
        exact FieldExpr.run_preserves_below a base s s1 h1 r (lt_of_lt_of_le hr hfresh.2)
      cases h2 : b.run (base + a.size) s1 with
      | none =>
        have hvalB := hb (base + a.size) s1 hfreshB
        simp only [h2, Option.map_none] at hvalB
        have hvalB0 : b.value s.registers = none := henv.symm.trans hvalB
        simp [FieldExpr.value, FieldExpr.run, h1, h2, hvalA, hvalB0]
      | some s2 =>
        have hvalB := hb (base + a.size) s1 hfreshB
        simp only [h2, Option.map_some] at hvalB
        have hvalB0 : b.value s.registers = some (s2.registers (base + a.size)) := henv.symm.trans hvalB
        have hkeep : s2.registers base = s1.registers base :=
          FieldExpr.run_preserves_below b (base + a.size) s1 s2 h2 base (by
            have hp := FieldExpr.size_pos a
            omega)
        cases hv : fieldOpValue op (s2.registers base) (s2.registers (base + a.size)) with
        | none =>
          have hv0 := hv
          rw [hkeep] at hv0
          simp [FieldExpr.value, FieldExpr.run, h1, h2, hvalA, hvalB0, hv, hv0]
        | some v =>
          have hv0 := hv
          rw [hkeep] at hv0
          simp [FieldExpr.value, FieldExpr.run, h1, h2, hvalA, hvalB0, hv, hv0]

theorem instruction_at_prefix (before after : Program) (instruction : Instruction) :
    (before ++ instruction :: after)[before.length]? = some instruction := by
  simp

theorem execute_field_operation (p : Program) (s : MachineState) (op : FieldOp)
    (dst left right next : ℕ)
    (hat : p[s.pc]? = some (emitFieldOp op dst left right next)) :
    execute p 1 s = (fieldOpValue op (s.registers left) (s.registers right)).map
      (fun x => {s with pc := next, registers := Function.update s.registers dst x}) := by
  cases op with
  | add => simp [execute, step, hat, emitFieldOp, fieldOpValue]
  | sub => simp [execute, step, hat, emitFieldOp, fieldOpValue]
  | mul => simp [execute, step, hat, emitFieldOp, fieldOpValue]
  | div =>
    by_cases hz : s.registers right = 0 <;>
      simp [execute, step, hat, emitFieldOp, fieldOpValue, hz]

/-- Exact execution of compiled code in any surrounding program. The instruction
count is the syntax size, including loads of rational literals and copies.
This is an actual `execute` equality, not a hand-defined arithmetic charge. -/
theorem FieldExpr.compile_execute (e : FieldExpr) (before after : Program) (base : ℕ)
    (s : MachineState) (hpc : s.pc = before.length) :
    execute (before ++ e.compile before.length base ++ after) e.size s = e.run base s := by
  induction e generalizing before after base s with
  | lit q => simp [FieldExpr.compile, FieldExpr.size, execute, step, hpc, FieldExpr.run]
  | reg r => simp [FieldExpr.compile, FieldExpr.size, execute, step, hpc, FieldExpr.run]
  | binary op a b ha hb =>
    let rightBase := base + a.size
    let rightStart := before.length + a.size
    let next := before.length + a.size + b.size + 1
    let operation := emitFieldOp op base base rightBase next
    let p := before ++ (a.binary op b).compile before.length base ++ after
    have hA : execute p a.size s = a.run base s := by
      simpa [p, FieldExpr.compile, rightBase, rightStart, next, operation, List.append_assoc] using
        ha before (b.compile rightStart rightBase ++ operation :: after) base s hpc
    change execute p (a.size + b.size + 1) s = _
    rw [execute_add, execute_add, hA]
    cases h1 : a.run base s with
    | none => simp [FieldExpr.run, h1]
    | some s1 =>
      let beforeB := before ++ a.compile before.length base
      have hpc1 : s1.pc = beforeB.length := by
        have hp := FieldExpr.run_pc a base s s1 h1
        simpa [beforeB, FieldExpr.compile_length, hpc] using hp
      have hB : execute p b.size s1 = b.run rightBase s1 := by
        simpa [p, beforeB, FieldExpr.compile, rightBase, rightStart, next, operation,
          FieldExpr.compile_length, List.append_assoc] using
          hb beforeB (operation :: after) rightBase s1 hpc1
      cases h2 : b.run rightBase s1 with
      | none => simp [FieldExpr.run, h1, hB, h2, rightBase]
      | some s2 =>
        let beforeOp := beforeB ++ b.compile rightStart rightBase
        have hpc2 : s2.pc = beforeOp.length := by
          have hp := FieldExpr.run_pc b rightBase s1 s2 h2
          simpa [beforeOp, beforeB, FieldExpr.compile_length, hpc1, Nat.add_assoc] using hp
        have hat : p[s2.pc]? = some operation := by
          rw [hpc2]
          simpa [p, beforeOp, beforeB, FieldExpr.compile, rightBase, rightStart, next,
            operation, List.append_assoc] using instruction_at_prefix beforeOp after operation
        have hop : execute p 1 s2 =
            (fieldOpValue op (s2.registers base) (s2.registers rightBase)).map
              (fun x => {s2 with pc := next, registers := Function.update s2.registers base x}) :=
          execute_field_operation p s2 op base base rightBase next hat
        have hnext : next = s2.pc + 1 := by
          simp [next, hpc2, beforeOp, beforeB, FieldExpr.compile_length, rightStart, Nat.add_assoc]
        cases hv : fieldOpValue op (s2.registers base) (s2.registers rightBase) with
        | none => simp [FieldExpr.run, h1, hB, h2, hop, hv, rightBase]
        | some v => simp [FieldExpr.run, h1, hB, h2, hop, hv, rightBase, hnext]

theorem FieldExpr.run_preserves_memory_indices (e : FieldExpr) (base : ℕ) (s s' : MachineState)
    (h : e.run base s = some s') : s'.memory = s.memory ∧ s'.indices = s.indices := by
  induction e generalizing base s s' with
  | lit q =>
    simp only [FieldExpr.run, Option.some.injEq] at h
    subst s'
    exact ⟨rfl, rfl⟩
  | reg r =>
    simp only [FieldExpr.run, Option.some.injEq] at h
    subst s'
    exact ⟨rfl, rfl⟩
  | binary op a b ha hb =>
    cases h1 : a.run base s with
    | none => simp [FieldExpr.run, h1] at h
    | some s1 =>
      cases h2 : b.run (base + a.size) s1 with
      | none => simp [FieldExpr.run, h1, h2] at h
      | some s2 =>
        cases hv : fieldOpValue op (s2.registers base) (s2.registers (base + a.size)) with
        | none => simp [FieldExpr.run, h1, h2, hv] at h
        | some v =>
          simp [FieldExpr.run, h1, h2, hv] at h
          subst s'
          have hm1 := ha base s s1 h1
          have hm2 := hb (base + a.size) s1 s2 h2
          exact ⟨hm2.1.trans hm1.1, hm2.2.trans hm1.2⟩

/-- A finite executable program for every valid field expression. It halts after
exactly `size` transitions and preserves inputs, memory and index registers. -/
theorem FieldExpr.compiled_correct (e : FieldExpr) (base : ℕ) (s : MachineState) (v : ℝ)
    (hpc : s.pc = 0) (hfresh : e.variableBound ≤ base) (hvalue : e.value s.registers = some v) :
    ∃ s' : MachineState,
      execute (e.compile 0 base ++ [.halt]) e.size s = some s' ∧
      Halted (e.compile 0 base ++ [.halt]) s' ∧ s'.registers base = v ∧ s'.pc = e.size ∧
      (∀ j < base, s'.registers j = s.registers j) ∧ s'.indices = s.indices ∧ s'.memory = s.memory := by
  have hsem := FieldExpr.value_eq_run e base s hfresh
  cases hr : e.run base s with
  | none => simp [hr, hvalue] at hsem
  | some s' =>
    have hresult : s'.registers base = v := by
      simpa [hr, hvalue] using hsem.symm
    have hpc' : s'.pc = e.size := by simpa [hpc] using FieldExpr.run_pc e base s s' hr
    have hexec : execute (e.compile 0 base ++ [.halt]) e.size s = some s' := by
      have he := FieldExpr.compile_execute e [] [.halt] base s hpc
      simpa [hr] using he
    have hhalt : Halted (e.compile 0 base ++ [.halt]) s' := by
      unfold Halted
      rw [hpc', ← FieldExpr.compile_length e 0 base]
      exact instruction_at_prefix (e.compile 0 base) [] .halt
    have hm := FieldExpr.run_preserves_memory_indices e base s s' hr
    exact ⟨s', hexec, hhalt, hresult, hpc', FieldExpr.run_preserves_below e base s s' hr, hm.2, hm.1⟩

/-- The same compiler is compositional: a block may be embedded after arbitrary
caller instructions, with an arbitrary continuation. Its exact cost and frame
properties hold at the caller's program counter. -/
theorem FieldExpr.compiled_block_correct (e : FieldExpr) (before after : Program)
    (base : ℕ) (s : MachineState) (v : ℝ) (hpc : s.pc = before.length)
    (hfresh : e.variableBound ≤ base) (hvalue : e.value s.registers = some v) :
    ∃ s' : MachineState,
      execute (before ++ e.compile before.length base ++ after) e.size s = some s' ∧
      s'.registers base = v ∧ s'.pc = before.length + e.size ∧
      (∀ j < base, s'.registers j = s.registers j) ∧
      s'.indices = s.indices ∧ s'.memory = s.memory := by
  have hsem := FieldExpr.value_eq_run e base s hfresh
  cases hr : e.run base s with
  | none => simp [hr, hvalue] at hsem
  | some s' =>
    have hresult : s'.registers base = v := by simpa [hr, hvalue] using hsem.symm
    have hpc' : s'.pc = before.length + e.size := by
      simpa [hpc] using FieldExpr.run_pc e base s s' hr
    have hexec : execute (before ++ e.compile before.length base ++ after) e.size s = some s' := by
      simpa [hr] using FieldExpr.compile_execute e before after base s hpc
    have hm := FieldExpr.run_preserves_memory_indices e base s s' hr
    exact ⟨s', hexec, hresult, hpc', FieldExpr.run_preserves_below e base s s' hr, hm.2, hm.1⟩

/-- One weighted conditional-expectation score, as fixed rational/field syntax.
Registers 0..7 hold z.re,z.im,S,T.re,T.im,U,N,gamma. -/
def scalarSignScoreExpr : FieldExpr :=
  let add := FieldExpr.binary FieldOp.add
  let sub := FieldExpr.binary FieldOp.sub
  let mul := FieldExpr.binary FieldOp.mul
  let div := FieldExpr.binary FieldOp.div
  let zr := FieldExpr.reg 0
  let zi := FieldExpr.reg 1
  let S := FieldExpr.reg 2
  let tr := FieldExpr.reg 3
  let ti := FieldExpr.reg 4
  let U := FieldExpr.reg 5
  let N := FieldExpr.reg 6
  let gamma := FieldExpr.reg 7
  let two := FieldExpr.lit 2
  let normz := add (mul zr zr) (mul zi zi)
  let first := add normz S
  let fourth0 := mul normz normz
  let fourth1 := mul (mul (FieldExpr.lit 4) normz) S
  let fourth2 := mul two (add (mul (sub (mul zr zr) (mul zi zi)) tr) (mul (mul (mul two zr) zi) ti))
  let fourth3 := mul (mul two S) S
  let fourth4 := add (mul tr tr) (mul ti ti)
  let fourth5 := mul two U
  let fourth := sub (add (add (add (add fourth0 fourth1) fourth2) fourth3) fourth4) fourth5
  let denominator := mul (mul (FieldExpr.lit 6) N) N
  mul gamma (sub (div first N) (div fourth denominator))

theorem scalarSignScoreExpr_size : scalarSignScoreExpr.size = 85 := by rfl

theorem scalarSignScoreExpr_variableBound : scalarSignScoreExpr.variableBound = 8 := by rfl

noncomputable def scalarSignScoreRegisters (z : ℂ) (S : ℝ) (T : ℂ) (U N gamma : ℝ) : ℕ → ℝ
  | 0 => z.re
  | 1 => z.im
  | 2 => S
  | 3 => T.re
  | 4 => T.im
  | 5 => U
  | 6 => N
  | 7 => gamma
  | _ => 0

theorem scalarSignScoreExpr_value (z : ℂ) (S : ℝ) (T : ℂ) (U N gamma : ℝ) (hN : N ≠ 0) :
    scalarSignScoreExpr.value (scalarSignScoreRegisters z S T U N gamma) =
      some (gamma * signScore z S T U N) := by
  simp only [scalarSignScoreExpr, FieldExpr.value, scalarSignScoreRegisters, fieldOpValue]
  simp [hN, signScore, signSecondMoment, signFourthMoment, Complex.normSq_apply,
    pow_two, Complex.mul_re, Complex.mul_im]
  ring_nf
  simp

def scalarSignScoreProgram : Program := scalarSignScoreExpr.compile 0 8 ++ [.halt]

theorem scalarSignScoreProgram_length : scalarSignScoreProgram.length = 86 := by
  simp [scalarSignScoreProgram, FieldExpr.compile_length, scalarSignScoreExpr_size]

noncomputable def scalarSignScoreInput (z : ℂ) (S : ℝ) (T : ℂ) (U N gamma : ℝ)
    (memory : ℕ → ℝ) (indices : ℕ → ℕ) : MachineState where
  pc := 0
  registers := scalarSignScoreRegisters z S T U N gamma
  memory := memory
  indices := indices

/-- One fixed real-field program, independent of all input scalar values,
computes a weighted conditional-expectation score in exactly 85 transitions.
Both divisions are guarded; N≠0 supplies the required valid-input certificate. -/
theorem scalarSignScoreProgram_correct (z : ℂ) (S : ℝ) (T : ℂ) (U N gamma : ℝ)
    (hN : N ≠ 0) (memory : ℕ → ℝ) (indices : ℕ → ℕ) :
    ∃ s' : MachineState,
      execute scalarSignScoreProgram 85 (scalarSignScoreInput z S T U N gamma memory indices) = some s' ∧
      Halted scalarSignScoreProgram s' ∧ s'.registers 8 = gamma * signScore z S T U N ∧
      s'.memory = memory ∧ s'.indices = indices ∧
      ∀ j < 8, s'.registers j = scalarSignScoreRegisters z S T U N gamma j := by
  have hfresh : scalarSignScoreExpr.variableBound ≤ 8 := by
    rw [scalarSignScoreExpr_variableBound]
  have hval : scalarSignScoreExpr.value
      (scalarSignScoreInput z S T U N gamma memory indices).registers =
      some (gamma * signScore z S T U N) := scalarSignScoreExpr_value z S T U N gamma hN
  obtain ⟨s', he, hh, hv, hp, hframe, hi, hm⟩ := FieldExpr.compiled_correct
    scalarSignScoreExpr 8 (scalarSignScoreInput z S T U N gamma memory indices)
    (gamma * signScore z S T U N) rfl hfresh hval
  refine ⟨s', ?_, ?_, hv, hm, hi, hframe⟩
  · simpa only [scalarSignScoreProgram, scalarSignScoreExpr_size] using he
  · simpa only [scalarSignScoreProgram] using hh

/-- A score block can be placed in a larger uniform machine program. The
registers below `base`, including all eight inputs, remain available to the
caller; memory and index registers are unchanged. -/
theorem scalarSignScore_block_correct (before after : Program) (base : ℕ)
    (s : MachineState) (z : ℂ) (S : ℝ) (T : ℂ) (U N gamma : ℝ)
    (hpc : s.pc = before.length) (hfresh : 8 ≤ base) (hN : N ≠ 0)
    (hinputs : ∀ j < 8, s.registers j = scalarSignScoreRegisters z S T U N gamma j) :
    ∃ s' : MachineState,
      execute (before ++ scalarSignScoreExpr.compile before.length base ++ after) 85 s = some s' ∧
      s'.registers base = gamma * signScore z S T U N ∧
      s'.pc = before.length + 85 ∧
      (∀ j < base, s'.registers j = s.registers j) ∧
      s'.indices = s.indices ∧ s'.memory = s.memory := by
  have hval : scalarSignScoreExpr.value s.registers = some (gamma * signScore z S T U N) := by
    rw [FieldExpr.value_congr scalarSignScoreExpr s.registers
      (scalarSignScoreRegisters z S T U N gamma) (by
        simpa only [scalarSignScoreExpr_variableBound] using hinputs)]
    exact scalarSignScoreExpr_value z S T U N gamma hN
  have hbound : scalarSignScoreExpr.variableBound ≤ base := by
    simpa only [scalarSignScoreExpr_variableBound] using hfresh
  simpa only [scalarSignScoreExpr_size] using FieldExpr.compiled_block_correct
    scalarSignScoreExpr before after base s (gamma * signScore z S T U N) hpc hbound hval

/-! Cached conditional-expectation selector refinement. -/

open scoped BigOperators

/-- Four cached fields per form. The original energy normalizers are separate
and never changed as signs are fixed. -/
structure SignMomentCache (m : ℕ) where
  z : Fin m → ℂ
  S : Fin m → ℝ
  T : Fin m → ℂ
  U : Fin m → ℝ

noncomputable def signMomentCacheOf {m : ℕ} (coeffs : List (Fin m → ℂ))
    (z : Fin m → ℂ) : SignMomentCache m where
  z := z
  S := signEnergy coeffs
  T := signSquareSum coeffs
  U := signFourthSum coeffs

/-- This update uses the removed coefficient and the four old cached fields,
without recomputing any suffix sum. -/
noncomputable def signMomentCacheAdvance {m : ℕ} (q : SignMomentCache m)
    (c : Fin m → ℂ) (positive : Bool) : SignMomentCache m where
  z := fun i => if positive then q.z i + c i else q.z i - c i
  S := fun i => q.S i - Complex.normSq (c i)
  T := fun i => q.T i - (c i) ^ 2
  U := fun i => q.U i - (Complex.normSq (c i)) ^ 2

noncomputable def signMomentCachePotential {m : ℕ} (γ N : Fin m → ℝ)
    (q : SignMomentCache m) : ℝ :=
  ∑ i, γ i * signScore (q.z i) (q.S i) (q.T i) (q.U i) (N i)

theorem signMomentCachePotential_of {m : ℕ} (γ N : Fin m → ℝ)
    (coeffs : List (Fin m → ℂ)) (z : Fin m → ℂ) :
    signMomentCachePotential γ N (signMomentCacheOf coeffs z) = signPotential γ N z coeffs := by
  rfl

theorem signMomentCacheAdvance_of {m : ℕ} (c : Fin m → ℂ)
    (coeffs : List (Fin m → ℂ)) (z : Fin m → ℂ) (positive : Bool) :
    signMomentCacheAdvance (signMomentCacheOf (c :: coeffs) z) c positive =
      signMomentCacheOf coeffs (fun i => if positive then z i + c i else z i - c i) := by
  cases positive <;>
    simp [signMomentCacheAdvance, signMomentCacheOf, signEnergy,
      signSquareSum, signFourthSum, add_sub_cancel_left]
  all_goals exact ⟨rfl, rfl, rfl⟩

theorem signMomentCachePotential_average {m : ℕ} (γ N : Fin m → ℝ)
    (q : SignMomentCache m) (c : Fin m → ℂ) :
    signMomentCachePotential γ N (signMomentCacheAdvance q c true) +
      signMomentCachePotential γ N (signMomentCacheAdvance q c false) =
      2 * signMomentCachePotential γ N q := by
  simp only [signMomentCachePotential, signMomentCacheAdvance, ↓reduceIte,
    Bool.false_eq_true, ← Finset.sum_add_distrib, ← mul_add, signScore_average]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- A cache-based deterministic selector. Each step forms the two candidate
caches once, compares their summed potentials, and chooses plus on a tie. This
is a functional refinement; a materialized RAM loop and its cost are separate. -/
noncomputable def cachedSignSelect {m : ℕ} (γ N : Fin m → ℝ) :
    SignMomentCache m → List (Fin m → ℂ) → List Bool × SignMomentCache m
  | q, [] => ([], q)
  | q, c :: coeffs =>
      let plus := signMomentCacheAdvance q c true
      let minus := signMomentCacheAdvance q c false
      if signMomentCachePotential γ N minus ≤ signMomentCachePotential γ N plus then
        let result := cachedSignSelect γ N plus coeffs
        (true :: result.1, result.2)
      else
        let result := cachedSignSelect γ N minus coeffs
        (false :: result.1, result.2)

theorem cachedSignSelect_length {m : ℕ} (γ N : Fin m → ℝ)
    (q : SignMomentCache m) (coeffs : List (Fin m → ℂ)) :
    (cachedSignSelect γ N q coeffs).1.length = coeffs.length := by
  induction coeffs generalizing q with
  | nil => rfl
  | cons c coeffs ih =>
    simp only [cachedSignSelect]
    split <;> simp only [List.length_cons, ih]

theorem cachedSignSelect_potential {m : ℕ} (γ N : Fin m → ℝ)
    (q : SignMomentCache m) (coeffs : List (Fin m → ℂ)) :
    signMomentCachePotential γ N q ≤
      signMomentCachePotential γ N (cachedSignSelect γ N q coeffs).2 := by
  induction coeffs generalizing q with
  | nil => exact le_rfl
  | cons c coeffs ih =>
    have havg := signMomentCachePotential_average γ N q c
    simp only [cachedSignSelect]
    split
    next h => exact le_trans (by linarith) (ih (signMomentCacheAdvance q c true))
    next h => exact le_trans (by linarith) (ih (signMomentCacheAdvance q c false))

theorem cachedSignSelect_refines {m : ℕ} (γ N : Fin m → ℝ)
    (coeffs : List (Fin m → ℂ)) (z : Fin m → ℂ) :
    (cachedSignSelect γ N (signMomentCacheOf coeffs z) coeffs).2 =
      signMomentCacheOf [] (greedySignSum γ N z coeffs) := by
  induction coeffs generalizing z with
  | nil => rfl
  | cons c coeffs ih =>
    simp only [cachedSignSelect, signMomentCacheAdvance_of, signMomentCachePotential_of,
      Bool.false_eq_true, ↓reduceIte, greedySignSum]
    split <;> exact ih _

theorem cachedSignSelect_signed_sum {m : ℕ} (γ N : Fin m → ℝ)
    (q : SignMomentCache m) (coeffs : List (Fin m → ℂ)) :
    (cachedSignSelect γ N q coeffs).2.z =
      fun i => q.z i + signedFormSum (cachedSignSelect γ N q coeffs).1 coeffs i := by
  induction coeffs generalizing q with
  | nil => funext i; simp [cachedSignSelect, signedFormSum]
  | cons c coeffs ih =>
    simp only [cachedSignSelect]
    split
    · rw [ih]
      funext i
      simp [signMomentCacheAdvance, signedFormSum, add_assoc]
    · rw [ih]
      funext i
      simp [signMomentCacheAdvance, signedFormSum]
      ring

/-- The same signs are returned with an exact cache invariant: all remaining
moments vanish at termination and the final sum is the previously proved greedy
sum. No repeated suffix-energy computation is used in `cachedSignSelect`. -/
theorem cachedSignSelect_correct {m : ℕ} (γ N : Fin m → ℝ)
    (coeffs : List (Fin m → ℂ)) (z : Fin m → ℂ) :
    let result := cachedSignSelect γ N (signMomentCacheOf coeffs z) coeffs
    result.1.length = coeffs.length ∧
      result.2.z = greedySignSum γ N z coeffs ∧
      (∀ i, result.2.S i = 0 ∧ result.2.T i = 0 ∧ result.2.U i = 0) ∧
      result.2.z = fun i => z i + signedFormSum result.1 coeffs i := by
  dsimp only
  refine ⟨cachedSignSelect_length γ N _ coeffs, ?_, ?_, cachedSignSelect_signed_sum γ N _ coeffs⟩
  · rw [cachedSignSelect_refines]
    rfl
  · rw [cachedSignSelect_refines]
    intro i
    simp [signMomentCacheOf, signEnergy, signSquareSum, signFourthSum]

noncomputable def cachedWeightedSigns {m : ℕ} (γ : Fin m → ℝ)
    (coeffs : List (Fin m → ℂ)) : List Bool :=
  (cachedSignSelect γ (signEnergy coeffs) (signMomentCacheOf coeffs (fun _ => 0)) coeffs).1

theorem cachedWeightedSigns_length {m : ℕ} (γ : Fin m → ℝ)
    (coeffs : List (Fin m → ℂ)) :
    (cachedWeightedSigns γ coeffs).length = coeffs.length := by
  exact cachedSignSelect_length γ (signEnergy coeffs) _ coeffs

theorem cachedWeightedSigns_weight_guarantee {m : ℕ} (γ : Fin m → ℝ)
    (coeffs : List (Fin m → ℂ)) (hγ : ∀ i, 0 ≤ γ i)
    (hN : ∀ i, 0 < signEnergy coeffs i) :
    (∑ i, γ i) / 5 ≤ ∑ i, if (1 / 4 : ℝ) ≤
      Complex.normSq (signedFormSum (cachedWeightedSigns γ coeffs) coeffs i) /
        signEnergy coeffs i then γ i else 0 := by
  have hcorrect := cachedSignSelect_correct γ (signEnergy coeffs) coeffs (fun _ => 0)
  have hsum : greedySignSum γ (signEnergy coeffs) (fun _ => 0) coeffs =
      fun i => signedFormSum (cachedWeightedSigns γ coeffs) coeffs i := by
    rw [← hcorrect.2.1]
    simpa only [cachedWeightedSigns, zero_add] using hcorrect.2.2.2
  simpa only [hsum] using greedySignSum_weight_guarantee γ coeffs hγ hN

noncomputable def cachedTwoWeightedSigns {m : ℕ} (γ : Fin m → ℝ)
    (left right : List (Fin m → ℂ)) : List Bool × List Bool :=
  let leftSigns := cachedWeightedSigns γ left
  let survivingWeights : Fin m → ℝ := fun i => if (1 / 4 : ℝ) ≤
    Complex.normSq (signedFormSum leftSigns left i) / signEnergy left i then γ i else 0
  (leftSigns, cachedWeightedSigns survivingWeights right)

/-- Both sequential choices are specified outputs of the cached selector,
rather than existentially chosen witnesses. The second call uses weights only
from the first call's surviving forms. -/
theorem cachedTwoWeightedSigns_correct {m : ℕ} (γ : Fin m → ℝ)
    (left right : List (Fin m → ℂ)) (hγ : ∀ i, 0 ≤ γ i)
    (hL : ∀ i, 0 < signEnergy left i) (hR : ∀ i, 0 < signEnergy right i) :
    let result := cachedTwoWeightedSigns γ left right
    result.1.length = left.length ∧ result.2.length = right.length ∧
      (∑ i, γ i) / 25 ≤ ∑ i, if
        ((1 / 4 : ℝ) ≤ Complex.normSq (signedFormSum result.1 left i) / signEnergy left i) ∧
        ((1 / 4 : ℝ) ≤ Complex.normSq (signedFormSum result.2 right i) / signEnergy right i)
        then γ i else 0 := by
  let leftSigns := cachedWeightedSigns γ left
  let γ' : Fin m → ℝ := fun i => if (1 / 4 : ℝ) ≤
    Complex.normSq (signedFormSum leftSigns left i) / signEnergy left i then γ i else 0
  have hγ' : ∀ i, 0 ≤ γ' i := by
    intro i
    dsimp [γ']
    split
    · exact hγ i
    · exact le_rfl
  have hfirst := cachedWeightedSigns_weight_guarantee γ left hγ hL
  have hsecond := cachedWeightedSigns_weight_guarantee γ' right hγ' hR
  refine ⟨cachedWeightedSigns_length γ left, cachedWeightedSigns_length γ' right, ?_⟩
  change (∑ i, γ i) / 25 ≤ ∑ i, if
    ((1 / 4 : ℝ) ≤ Complex.normSq (signedFormSum leftSigns left i) / signEnergy left i) ∧
    ((1 / 4 : ℝ) ≤ Complex.normSq (signedFormSum (cachedWeightedSigns γ' right) right i) /
      signEnergy right i) then γ i else 0
  have hfirst' : (∑ i, γ i) / 5 ≤ ∑ i, γ' i := hfirst
  calc
    (∑ i, γ i) / 25 ≤ (∑ i, γ' i) / 5 := by linarith
    _ ≤ ∑ i, if (1 / 4 : ℝ) ≤
        Complex.normSq (signedFormSum (cachedWeightedSigns γ' right) right i) / signEnergy right i
        then γ' i else 0 := hsecond
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hleft : (1 / 4 : ℝ) ≤
        Complex.normSq (signedFormSum leftSigns left i) / signEnergy left i
      · simp only [γ', hleft, ite_true, true_and]
      · simp only [γ', hleft, ite_false, false_and, ite_self]

/-! Actual least-squared-dyadic normalization program. -/

/-- Compute the least dyadic scale s with n ≤ s² using only index arithmetic.
Index 0 holds n; 1 is s; 2 is s²; 3 and 4 are constants 1 and 2; 5 is log₂ s.
Every arithmetic and control instruction is charged. -/
def dyadicScaleProgram : Program := [
  .indexLiteral 1 1 1,
  .indexLiteral 3 1 2,
  .indexLiteral 4 2 3,
  .indexLiteral 5 0 4,
  .indexMul 2 1 1 5,
  .indexBranchLT 2 0 6 8,
  .indexMul 1 1 4 7,
  .indexAdd 5 5 3 4,
  .halt]

noncomputable def dyadicScaleRound (s : MachineState) (j : ℕ) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update (Function.update s.indices
      2 ((2 ^ j) ^ 2)) 1 (2 ^ (j + 1))) 5 (j + 1)}

theorem dyadicScaleRound_execution (s : MachineState) (j n : ℕ)
    (hpc : s.pc = 4) (hn : s.indices 0 = n) (hs : s.indices 1 = 2 ^ j)
    (hj : s.indices 5 = j) (h1 : s.indices 3 = 1) (h2 : s.indices 4 = 2)
    (hsmall : (2 ^ j) ^ 2 < n) :
    execute dyadicScaleProgram 4 s = some (dyadicScaleRound s j) := by
  have hsmall' : 2 ^ j * 2 ^ j < n := by simpa only [pow_two] using hsmall
  simp [execute, step, dyadicScaleProgram, hpc, hn, hs, hj, h1, h2,
    pow_succ, hsmall', dyadicScaleRound]

/-- Exact loop execution from exponent j to the least terminating exponent j+k.
The final halt instruction is observed after 4k+2 transitions. -/
theorem dyadicScaleProgram_loop (k j n : ℕ) (s : MachineState)
    (hpc : s.pc = 4) (hn : s.indices 0 = n) (hs : s.indices 1 = 2 ^ j)
    (hj : s.indices 5 = j) (h1 : s.indices 3 = 1) (h2 : s.indices 4 = 2)
    (hlarge : n ≤ (2 ^ (j + k)) ^ 2)
    (hminimal : ∀ i < j + k, (2 ^ i) ^ 2 < n) :
    ∃ s' : MachineState,
      execute dyadicScaleProgram (4 * k + 2) s = some s' ∧
      Halted dyadicScaleProgram s' ∧ s'.indices 0 = n ∧
      s'.indices 1 = 2 ^ (j + k) ∧ s'.indices 5 = j + k ∧
      s'.indices 2 = (2 ^ (j + k)) ^ 2 ∧
      s'.registers = s.registers ∧ s'.memory = s.memory := by
  induction k generalizing j s with
  | zero =>
    let final : MachineState := {s with
      pc := 8
      indices := Function.update s.indices 2 ((2 ^ j) ^ 2)}
    refine ⟨final, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · simp [execute, step, dyadicScaleProgram, hpc, hs, hn, pow_two, final]
      simpa only [Nat.add_zero, pow_two] using hlarge
    · simp [Halted, dyadicScaleProgram, final]
    · simpa [final] using hn
    · simpa [final] using hs
    · simpa [final] using hj
    · simp [final]
  | succ k ih =>
    have hsmall : (2 ^ j) ^ 2 < n := hminimal j (by omega)
    have hround := dyadicScaleRound_execution s j n hpc hn hs hj h1 h2 hsmall
    let r := dyadicScaleRound s j
    have hlarge' : n ≤ (2 ^ (j + 1 + k)) ^ 2 := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hlarge
    have hminimal' : ∀ i < j + 1 + k, (2 ^ i) ^ 2 < n := by
      intro i hi
      exact hminimal i (by omega)
    obtain ⟨s', he, hh, hn', hs', hj', hsq', hr', hm'⟩ := ih (j + 1) r rfl
      (by simpa [r, dyadicScaleRound] using hn)
      (by simp [r, dyadicScaleRound]) (by simp [r, dyadicScaleRound])
      (by simpa [r, dyadicScaleRound] using h1)
      (by simpa [r, dyadicScaleRound] using h2) hlarge' hminimal'
    refine ⟨s', ?_, hh, hn', ?_, ?_, ?_, hr', hm'⟩
    · have hcost : 4 * (k + 1) + 2 = 4 + (4 * k + 2) := by omega
      rw [hcost, execute_add, hround]
      exact he
    · simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hs'
    · omega
    · simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hsq'

noncomputable def dyadicScaleInput (n : ℕ) (registers memory : ℕ → ℝ) : MachineState where
  pc := 0
  registers := registers
  indices := fun r => if r = 0 then n else 0
  memory := memory

noncomputable def dyadicScaleReady (n : ℕ) (registers memory : ℕ → ℝ) : MachineState :=
  {dyadicScaleInput n registers memory with
    pc := 4
    indices := Function.update (Function.update (Function.update (Function.update
      (dyadicScaleInput n registers memory).indices 1 1) 3 1) 4 2) 5 0}

theorem dyadicScaleProgram_setup (n : ℕ) (registers memory : ℕ → ℝ) :
    execute dyadicScaleProgram 4 (dyadicScaleInput n registers memory) =
      some (dyadicScaleReady n registers memory) := by
  simp [execute, step, dyadicScaleProgram, dyadicScaleInput, dyadicScaleReady]

theorem least_squared_dyadic_exponent_le (n k : ℕ)
    (hminimal : ∀ j < k, (2 ^ j) ^ 2 < n) : k ≤ n := by
  by_contra h
  have hsmall := hminimal n (by omega)
  have hp := n.lt_two_pow_self
  have hpos := Nat.two_pow_pos n
  nlinarith

/-- One fixed nine-entry program computes the least squared dyadic normalizer.
Its exact valid-transition count is 4k+6; in particular it costs at most 4n+6.
Real registers and all memory are preserved, including arbitrary caller data. -/
theorem dyadicScaleProgram_correct (n : ℕ) (hn : 1 ≤ n) (registers memory : ℕ → ℝ) :
    ∃ (k : ℕ) (s : MachineState),
      execute dyadicScaleProgram (4 * k + 6) (dyadicScaleInput n registers memory) = some s ∧
      Halted dyadicScaleProgram s ∧
      s.indices 0 = n ∧ s.indices 1 = 2 ^ k ∧ s.indices 5 = k ∧
      n ≤ (s.indices 1) ^ 2 ∧ (∀ j < k, (2 ^ j) ^ 2 < n) ∧
      s.indices 1 ≤ 2 * n ∧ 4 * k + 6 ≤ 4 * n + 6 ∧
      s.registers = registers ∧ s.memory = memory := by
  obtain ⟨k, hlarge, hminimal, hscale⟩ := exists_least_squared_dyadic n hn
  obtain ⟨s, he, hh, hn', hs, hk, hsq, hr, hm⟩ := dyadicScaleProgram_loop
    k 0 n (dyadicScaleReady n registers memory) rfl
    (by simp [dyadicScaleReady, dyadicScaleInput])
    (by simp [dyadicScaleReady]) (by simp [dyadicScaleReady])
    (by simp [dyadicScaleReady]) (by simp [dyadicScaleReady])
    (by simpa using hlarge) (by simpa using hminimal)
  simp only [zero_add] at hs hk
  refine ⟨k, s, ?_, hh, hn', hs, hk, ?_, hminimal, ?_, ?_, hr, hm⟩
  · have hcost : 4 * k + 6 = 4 + (4 * k + 2) := by omega
    rw [hcost, execute_add, dyadicScaleProgram_setup]
    exact he
  · simpa only [hs] using hlarge
  · simpa only [hs] using hscale
  · have hkbound := least_squared_dyadic_exponent_le n k hminimal
    omega

/-! Actual population score reduction and counted-loop execution. -/

open scoped BigOperators

noncomputable def countedLoopBump (s : MachineState) (counter one header : ℕ) : MachineState :=
  {s with
    pc := header
    indices := Function.update s.indices counter (s.indices counter + s.indices one)}

/-- A compositional actual-execution rule for a counted RAM loop. The caller
must prove the body executes, establishes the next invariant, and costs at most
C. The rule charges every guard and increment and the final failed guard. It
does not replace the body obligation by a cost oracle or an axiom. -/
theorem countedLoop_execution (p : Program) (counter limit one header body increment exit N C : ℕ)
    (hdifferentLimit : counter ≠ limit) (hdifferentOne : counter ≠ one)
    (hguard : p[header]? = some (.indexBranchLT counter limit body exit))
    (hincrement : p[increment]? = some (.indexAdd counter counter one header))
    (Inv : ℕ → MachineState → Prop)
    (hbody : ∀ (j : ℕ) (s : MachineState), j < N → s.pc = header →
      s.indices counter = j → s.indices limit = N → s.indices one = 1 → Inv j s →
      ∃ (t : ℕ) (s' : MachineState),
        execute p t {s with pc := body} = some s' ∧ t ≤ C ∧
        s'.pc = increment ∧ s'.indices counter = j ∧ s'.indices limit = N ∧
        s'.indices one = 1 ∧ Inv (j + 1) (countedLoopBump s' counter one header))
    (remaining j : ℕ) (s : MachineState) (hcount : j + remaining = N)
    (hpc : s.pc = header) (hj : s.indices counter = j)
    (hN : s.indices limit = N) (h1 : s.indices one = 1) (hInv : Inv j s) :
    ∃ (t : ℕ) (s' : MachineState),
      execute p t s = some s' ∧ s'.pc = exit ∧ s'.indices counter = N ∧
      s'.indices limit = N ∧ s'.indices one = 1 ∧
      Inv N {s' with pc := header} ∧ t ≤ remaining * (C + 2) + 1 := by
  induction remaining generalizing j s with
  | zero =>
    have hjN : j = N := by omega
    rw [hjN] at hj hInv
    let final : MachineState := {s with pc := exit}
    refine ⟨1, final, ?_, rfl, hj, hN, h1, ?_, by omega⟩
    · simp [execute, step, hpc, hguard, hj, hN, final]
    · have hback : {final with pc := header} = s := by
        cases s
        simp_all [final]
      rw [hback]
      exact hInv
  | succ remaining ih =>
    have hjlt : j < N := by omega
    obtain ⟨tb, sb, heBody, hcBody, hpBody, hjBody, hnBody, h1Body, hInvBody⟩ :=
      hbody j s hjlt hpc hj hN h1 hInv
    have heGuard : execute p 1 s = some {s with pc := body} := by
      simp [execute, step, hpc, hguard, hj, hN, hjlt]
    have heIncrement : execute p 1 sb = some (countedLoopBump sb counter one header) := by
      simp [execute, step, hpBody, hincrement, countedLoopBump]
    let next := countedLoopBump sb counter one header
    have hnextCounter : next.indices counter = j + 1 := by
      simp [next, countedLoopBump, hjBody, h1Body]
    have hnextLimit : next.indices limit = N := by
      simpa [next, countedLoopBump, Ne.symm hdifferentLimit] using hnBody
    have hnextOne : next.indices one = 1 := by
      simpa [next, countedLoopBump, Ne.symm hdifferentOne] using h1Body
    obtain ⟨t, s', he, hp, hc, hn, ho, hi, hcost⟩ := ih (j + 1) next (by omega) rfl
      hnextCounter hnextLimit hnextOne hInvBody
    refine ⟨1 + tb + 1 + t, s', ?_, hp, hc, hn, ho, hi, ?_⟩
    · rw [execute_add, execute_add, execute_add, heGuard]
      simpa [heBody, heIncrement] using he
    · calc
        1 + tb + 1 + t ≤ 1 + C + 1 + (remaining * (C + 2) + 1) := by omega
        _ = (remaining + 1) * (C + 2) + 1 := by ring

structure SignScoreRow where
  z : ℂ
  S : ℝ
  T : ℂ
  U : ℝ
  N : ℝ
  weight : ℝ

noncomputable def SignScoreRow.registers (row : SignScoreRow) : ℕ → ℝ :=
  scalarSignScoreRegisters row.z row.S row.T row.U row.N row.weight

noncomputable def SignScoreRow.score (row : SignScoreRow) : ℝ :=
  row.weight * signScore row.z row.S row.T row.U row.N

def scoreSumPrefix : Program := [
  .literal 10 0 1,
  .indexLiteral 1 0 2,
  .indexLiteral 2 1 3,
  .indexLiteral 3 0 4,
  .indexBranchLT 1 0 5 108,
  .read 0 3 6, .indexAdd 3 3 2 7,
  .read 1 3 8, .indexAdd 3 3 2 9,
  .read 2 3 10, .indexAdd 3 3 2 11,
  .read 3 3 12, .indexAdd 3 3 2 13,
  .read 4 3 14, .indexAdd 3 3 2 15,
  .read 5 3 16, .indexAdd 3 3 2 17,
  .read 6 3 18, .indexAdd 3 3 2 19,
  .read 7 3 20, .indexAdd 3 3 2 21]

def scoreSumSuffix : Program := [
  .add 10 10 32 107,
  .indexAdd 1 1 2 4,
  .halt]

/-- One fixed program sums a population of preloaded eight-field score rows.
Index 0 supplies the population size. Memory row i occupies cells 8i..8i+7;
the output is real register 10. The score compiler uses scratch from 32. -/
def scoreSumProgram : Program :=
  scoreSumPrefix ++ scalarSignScoreExpr.compile 21 32 ++ scoreSumSuffix

theorem scoreSumProgram_length : scoreSumProgram.length = 109 := by
  simp [scoreSumProgram, scoreSumPrefix, scoreSumSuffix, FieldExpr.compile_length,
    scalarSignScoreExpr_size]

theorem scoreSumProgram_prefix (j : ℕ) (hj : j < 21) :
    scoreSumProgram[j]? = scoreSumPrefix[j]? := by
  unfold scoreSumProgram
  rw [List.append_assoc]
  exact List.getElem?_append_left (by simpa only [scoreSumPrefix, List.length_cons,
    List.length_nil] using hj)

noncomputable def scoreRowPartial (s : MachineState) (j : ℕ) : MachineState :=
  {s with
    pc := 5 + 2 * j
    registers := fun r => if r < j then s.memory (s.indices 3 + r) else s.registers r
    indices := Function.update s.indices 3 (s.indices 3 + j)}

noncomputable def scoreRowLoaded (s : MachineState) : MachineState := scoreRowPartial s 8

theorem scoreSumProgram_read_at (j : ℕ) (hj : j < 8) :
    scoreSumProgram[5 + 2 * j]? = some (.read j 3 (6 + 2 * j)) := by
  interval_cases j <;> rw [scoreSumProgram_prefix _ (by decide)] <;> rfl

theorem scoreSumProgram_address_at (j : ℕ) (hj : j < 8) :
    scoreSumProgram[6 + 2 * j]? = some (.indexAdd 3 3 2 (7 + 2 * j)) := by
  interval_cases j <;> rw [scoreSumProgram_prefix _ (by decide)] <;> rfl

theorem scoreRowPartial_pair (s : MachineState) (h1 : s.indices 2 = 1)
    (j : ℕ) (hj : j < 8) :
    execute scoreSumProgram 2 (scoreRowPartial s j) = some (scoreRowPartial s (j + 1)) := by
  have hregs : Function.update
      (fun r => if r < j then s.memory (s.indices 3 + r) else s.registers r)
      j (s.memory (s.indices 3 + j)) =
      (fun r => if r < j + 1 then s.memory (s.indices 3 + r) else s.registers r) := by
    funext r
    by_cases hr : r = j
    · subst r
      simp
    · by_cases hlt : r < j
      · simp [Function.update_of_ne hr, hlt, show r < j + 1 by omega]
      · simp [Function.update_of_ne hr, hlt, show ¬ r < j + 1 by omega]
  have hpc : 7 + 2 * j = 5 + 2 * (j + 1) := by omega
  simp [execute, step, scoreRowPartial, scoreSumProgram_read_at j hj,
    scoreSumProgram_address_at j hj, h1, hregs, hpc, Nat.add_assoc]

theorem scoreRowPartial_execution (s : MachineState) (h1 : s.indices 2 = 1)
    (j : ℕ) (hj : j ≤ 8) :
    execute scoreSumProgram (2 * j) (scoreRowPartial s 0) = some (scoreRowPartial s j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjlt : j < 8 := by omega
    have hcost : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [hcost, execute_add, ih (by omega)]
    exact scoreRowPartial_pair s h1 j hjlt

theorem scoreSumProgram_load (s : MachineState) (hpc : s.pc = 5) (h1 : s.indices 2 = 1) :
    execute scoreSumProgram 16 s = some (scoreRowLoaded s) := by
  have hzero : scoreRowPartial s 0 = s := by
    cases s
    simp_all [scoreRowPartial]
  simpa only [hzero, scoreRowLoaded] using scoreRowPartial_execution s h1 8 le_rfl

theorem scoreRowLoaded_inputs (s : MachineState) (j : ℕ) (hj : j < 8) :
    (scoreRowLoaded s).registers j = s.memory (s.indices 3 + j) := by
  simp [scoreRowLoaded, scoreRowPartial, hj]

theorem scoreRowLoaded_frame (s : MachineState) (j : ℕ) (hj : 8 ≤ j) :
    (scoreRowLoaded s).registers j = s.registers j := by
  simp [scoreRowLoaded, scoreRowPartial, show ¬ j < 8 by omega]

theorem scoreSumProgram_suffix (j : ℕ) (hj : j < 3) :
    scoreSumProgram[106 + j]? = scoreSumSuffix[j]? := by
  have hlen : (scoreSumPrefix ++ scalarSignScoreExpr.compile 21 32).length = 106 := by
    simp [scoreSumPrefix, FieldExpr.compile_length, scalarSignScoreExpr_size]
  unfold scoreSumProgram
  rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
  simp

/-- Actual row processing includes sixteen memory/address instructions,
eighty-five score instructions and one accumulator addition. -/
theorem scoreSumProgram_body (s : MachineState) (row : SignScoreRow)
    (hpc : s.pc = 5) (h1 : s.indices 2 = 1) (hN : row.N ≠ 0)
    (hmem : ∀ j < 8, s.memory (s.indices 3 + j) = row.registers j) :
    ∃ s' : MachineState,
      execute scoreSumProgram 102 s = some s' ∧ s'.pc = 107 ∧
      s'.registers 10 = s.registers 10 + row.score ∧
      s'.indices = Function.update s.indices 3 (s.indices 3 + 8) ∧
      s'.memory = s.memory := by
  let loaded := scoreRowLoaded s
  have hload := scoreSumProgram_load s hpc h1
  have hinputs : ∀ j < 8, loaded.registers j =
      scalarSignScoreRegisters row.z row.S row.T row.U row.N row.weight j := by
    intro j hj
    rw [scoreRowLoaded_inputs s j hj]
    exact hmem j hj
  obtain ⟨a, he, hv, hp, hf, hi, hm⟩ := scalarSignScore_block_correct
    scoreSumPrefix scoreSumSuffix 32 loaded row.z row.S row.T row.U row.N row.weight
    rfl (by omega) hN hinputs
  have hexpr : execute scoreSumProgram 85 loaded = some a := by
    simpa only [scoreSumProgram, show scoreSumPrefix.length = 21 by rfl] using he
  have hexpr' : execute scoreSumProgram 85 (scoreRowLoaded s) = some a := hexpr
  have hp' : a.pc = 106 := by simpa only [show scoreSumPrefix.length = 21 by rfl] using hp
  have hacc : a.registers 10 = s.registers 10 := by
    exact (hf 10 (by omega)).trans (scoreRowLoaded_frame s 10 (by omega))
  let final : MachineState := {a with
    pc := 107
    registers := Function.update a.registers 10 (a.registers 10 + a.registers 32)}
  have hadd : scoreSumProgram[106]? = some (.add 10 10 32 107) := by
    simpa only [Nat.add_zero, scoreSumSuffix, List.getElem?_cons_zero] using
      scoreSumProgram_suffix 0 (by omega)
  have headd : execute scoreSumProgram 1 a = some final := by
    simp [execute, step, hp', hadd, final]
  refine ⟨final, ?_, rfl, ?_, hi, hm⟩
  · have hcost : 102 = 16 + 85 + 1 := by rfl
    rw [hcost, execute_add, execute_add, hload]
    conv_lhs => arg 1; rw [Option.bind_some]
    rw [hexpr']
    exact headd
  · simp [final, hacc, hv, SignScoreRow.score]

noncomputable def scoreSumInvariant (rows : ℕ → SignScoreRow) (memory : ℕ → ℝ)
    (j : ℕ) (s : MachineState) : Prop :=
  s.memory = memory ∧ s.indices 3 = 8 * j ∧
    s.registers 10 = ∑ i ∈ Finset.range j, (rows i).score

theorem scoreSumProgram_loop (m : ℕ) (rows : ℕ → SignScoreRow) (memory : ℕ → ℝ)
    (hN : ∀ i < m, (rows i).N ≠ 0)
    (hmem : ∀ i < m, ∀ j < 8, memory (8 * i + j) = (rows i).registers j)
    (s : MachineState) (hpc : s.pc = 4) (hm : s.indices 0 = m)
    (hzero : s.indices 1 = 0) (h1 : s.indices 2 = 1)
    (hInv : scoreSumInvariant rows memory 0 s) :
    ∃ (t : ℕ) (s' : MachineState),
      execute scoreSumProgram t s = some s' ∧ Halted scoreSumProgram s' ∧
      s'.registers 10 = ∑ i ∈ Finset.range m, (rows i).score ∧
      s'.memory = memory ∧ t ≤ 104 * m + 1 := by
  have hguard : scoreSumProgram[4]? = some (.indexBranchLT 1 0 5 108) := by
    rw [scoreSumProgram_prefix _ (by omega)]
    rfl
  have hincrement : scoreSumProgram[107]? = some (.indexAdd 1 1 2 4) := by
    simpa only [scoreSumSuffix, List.getElem?_cons_succ, List.getElem?_cons_zero] using
      scoreSumProgram_suffix 1 (by omega)
  have hhalt : scoreSumProgram[108]? = some .halt := by
    simpa only [scoreSumSuffix, List.getElem?_cons_succ, List.getElem?_cons_zero] using
      scoreSumProgram_suffix 2 (by omega)
  have hbody : ∀ (j : ℕ) (a : MachineState), j < m → a.pc = 4 →
      a.indices 1 = j → a.indices 0 = m → a.indices 2 = 1 → scoreSumInvariant rows memory j a →
      ∃ (t : ℕ) (b : MachineState),
        execute scoreSumProgram t {a with pc := 5} = some b ∧ t ≤ 102 ∧
        b.pc = 107 ∧ b.indices 1 = j ∧ b.indices 0 = m ∧ b.indices 2 = 1 ∧
        scoreSumInvariant rows memory (j + 1) (countedLoopBump b 1 2 4) := by
    intro j a hj hp hc hl ho hi
    rcases hi with ⟨hMemory, hPointer, hAccumulator⟩
    have hrow : ∀ k < 8, ({a with pc := 5} : MachineState).memory
        (({a with pc := 5} : MachineState).indices 3 + k) = (rows j).registers k := by
      intro k hk
      change a.memory (a.indices 3 + k) = _
      rw [hPointer, hMemory]
      exact hmem j hj k hk
    obtain ⟨b, he, hp', ha, hi', hm'⟩ :=
      scoreSumProgram_body {a with pc := 5} (rows j) rfl ho (hN j hj) hrow
    refine ⟨102, b, he, le_rfl, hp', ?_, ?_, ?_, ?_⟩
    · simpa only [hi', Function.update_of_ne (by omega : (1 : ℕ) ≠ 3)] using hc
    · simpa only [hi', Function.update_of_ne (by omega : (0 : ℕ) ≠ 3)] using hl
    · simpa only [hi', Function.update_of_ne (by omega : (2 : ℕ) ≠ 3)] using ho
    · refine ⟨hm'.trans hMemory, ?_, ?_⟩
      · simp [countedLoopBump, hi', hPointer, Nat.mul_add]
      · change b.registers 10 = _
        rw [Finset.sum_range_succ, ← hAccumulator]
        exact ha
  obtain ⟨t, s', he, hp, hc, hl, ho, hi, ht⟩ := countedLoop_execution
    scoreSumProgram 1 0 2 4 5 107 108 m 102 (by omega) (by omega)
    hguard hincrement (scoreSumInvariant rows memory) hbody m 0 s (by omega)
    hpc hzero hm h1 hInv
  exact ⟨t, s', he, by simpa only [Halted, hp] using hhalt, hi.2.2, hi.1, by omega⟩

noncomputable def scoreSumInput (m : ℕ) (registers memory : ℕ → ℝ) : MachineState where
  pc := 0
  registers := registers
  indices := fun i => if i = 0 then m else 0
  memory := memory

noncomputable def scoreSumReady (m : ℕ) (registers memory : ℕ → ℝ) : MachineState :=
  {scoreSumInput m registers memory with
    pc := 4
    registers := Function.update registers 10 0
    indices := Function.update (Function.update (Function.update
      (scoreSumInput m registers memory).indices 1 0) 2 1) 3 0}

theorem scoreSumProgram_setup (m : ℕ) (registers memory : ℕ → ℝ) :
    execute scoreSumProgram 4 (scoreSumInput m registers memory) =
      some (scoreSumReady m registers memory) := by
  simp [execute, step, scoreSumProgram_prefix, scoreSumPrefix, scoreSumInput, scoreSumReady]

/-- The population size is input, not part of the program syntax. All row
loads, address increments, scalar instructions, additions and loop guards are
counted. The memory contract covers only the m valid rows; other cells and
initial real registers may be arbitrary. -/
theorem scoreSumProgram_correct (m : ℕ) (rows : ℕ → SignScoreRow)
    (registers memory : ℕ → ℝ) (hN : ∀ i < m, (rows i).N ≠ 0)
    (hmem : ∀ i < m, ∀ j < 8, memory (8 * i + j) = (rows i).registers j) :
    ∃ (t : ℕ) (s : MachineState),
      execute scoreSumProgram t (scoreSumInput m registers memory) = some s ∧
      Halted scoreSumProgram s ∧ s.registers 10 = ∑ i ∈ Finset.range m, (rows i).score ∧
      s.memory = memory ∧ t ≤ 104 * m + 5 := by
  obtain ⟨t, s, he, hh, hs, hm, ht⟩ := scoreSumProgram_loop m rows memory hN hmem
    (scoreSumReady m registers memory) rfl
    (by simp [scoreSumReady, scoreSumInput]) (by simp [scoreSumReady])
    (by simp [scoreSumReady]) (by simp [scoreSumInvariant, scoreSumReady, scoreSumInput])
  refine ⟨4 + t, s, ?_, hh, hs, hm, by omega⟩
  rw [execute_add, scoreSumProgram_setup]
  exact he

/-! Actual cached-moment assignments and row-update program. -/

/-- A compiled expression followed by an ordinary copy into a caller register.
All addresses and the assignment syntax are fixed independently of the inputs. -/
def fieldAssignmentCompile (dst : ℕ) (e : FieldExpr) (start base : ℕ) : Program :=
  e.compile start base ++ [.copy dst base (start + e.size + 1)]

theorem fieldAssignmentCompile_length (dst : ℕ) (e : FieldExpr) (start base : ℕ) :
    (fieldAssignmentCompile dst e start base).length = e.size + 1 := by
  simp [fieldAssignmentCompile, FieldExpr.compile_length]

/-- The assigned register may be a caller input. All other caller registers
below the scratch base, plus memory and index registers, are preserved. -/
theorem fieldAssignment_correct (dst : ℕ) (e : FieldExpr) (before after : Program)
    (base : ℕ) (s : MachineState) (v : ℝ) (hpc : s.pc = before.length)
    (hfresh : e.variableBound ≤ base) (hvalue : e.value s.registers = some v) :
    ∃ s' : MachineState,
      execute (before ++ fieldAssignmentCompile dst e before.length base ++ after) (e.size + 1) s = some s' ∧
      s'.pc = before.length + e.size + 1 ∧
      (∀ j < base, s'.registers j = Function.update s.registers dst v j) ∧
      s'.indices = s.indices ∧ s'.memory = s.memory := by
  let operation := Instruction.copy dst base (before.length + e.size + 1)
  let p := before ++ fieldAssignmentCompile dst e before.length base ++ after
  obtain ⟨a, he, hv, hp, hf, hi, hm⟩ := FieldExpr.compiled_block_correct
    e before (operation :: after) base s v hpc hfresh hvalue
  have hexpr : execute p e.size s = some a := by
    simpa only [p, fieldAssignmentCompile, operation, List.append_assoc,
      List.singleton_append] using he
  have hat : p[a.pc]? = some operation := by
    rw [hp]
    have hlen : (before ++ e.compile before.length base).length = before.length + e.size := by
      simp only [List.length_append, FieldExpr.compile_length]
    simpa only [p, fieldAssignmentCompile, operation, ← hlen, List.append_assoc,
      List.singleton_append] using instruction_at_prefix
        (before ++ e.compile before.length base) after operation
  let final : MachineState := {a with
    pc := before.length + e.size + 1
    registers := Function.update a.registers dst v}
  have hecopy : execute p 1 a = some final := by
    simp [execute, step, hat, operation, hv, final]
  refine ⟨final, ?_, rfl, ?_, hi, hm⟩
  · rw [execute_add, hexpr]
    exact hecopy
  · intro j hj
    by_cases hd : j = dst
    · subst j
      simp [final]
    · simpa only [final, Function.update_of_ne hd] using hf j hj

def fieldAssignmentsWork : List (ℕ × FieldExpr) → ℕ
  | [] => 0
  | (_, e) :: rest => e.size + 1 + fieldAssignmentsWork rest

def fieldAssignmentsBound : List (ℕ × FieldExpr) → ℕ
  | [] => 0
  | (dst, e) :: rest => max (dst + 1) (max e.variableBound (fieldAssignmentsBound rest))

def fieldAssignmentsCompile : List (ℕ × FieldExpr) → ℕ → ℕ → Program
  | [], _, _ => []
  | (dst, e) :: rest, start, base =>
      fieldAssignmentCompile dst e start base ++
        fieldAssignmentsCompile rest (start + e.size + 1) base

noncomputable def fieldAssignmentsValue : List (ℕ × FieldExpr) → (ℕ → ℝ) → Option (ℕ → ℝ)
  | [], env => some env
  | (dst, e) :: rest, env => do
      let v ← e.value env
      fieldAssignmentsValue rest (Function.update env dst v)

theorem fieldAssignmentsCompile_length (assignments : List (ℕ × FieldExpr)) (start base : ℕ) :
    (fieldAssignmentsCompile assignments start base).length = fieldAssignmentsWork assignments := by
  induction assignments generalizing start with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨dst, e⟩
    simp only [fieldAssignmentsCompile, List.length_append, fieldAssignmentCompile_length,
      ih, fieldAssignmentsWork]

/-- Sequential assignments refine immutable mathematical environments on all
caller registers. A caller proves the evaluated value of the entire sequence;
the compiler supplies real instructions, successful guarded execution, exact
work and all memory/index frames. -/
theorem fieldAssignments_correct (assignments : List (ℕ × FieldExpr))
    (before after : Program) (base : ℕ) (s : MachineState) (env outEnv : ℕ → ℝ)
    (hpc : s.pc = before.length) (hfresh : fieldAssignmentsBound assignments ≤ base)
    (hregisters : ∀ j < base, s.registers j = env j)
    (hvalue : fieldAssignmentsValue assignments env = some outEnv) :
    ∃ s' : MachineState,
      execute (before ++ fieldAssignmentsCompile assignments before.length base ++ after)
        (fieldAssignmentsWork assignments) s = some s' ∧
      s'.pc = before.length + fieldAssignmentsWork assignments ∧
      (∀ j < base, s'.registers j = outEnv j) ∧
      s'.indices = s.indices ∧ s'.memory = s.memory := by
  induction assignments generalizing before s env with
  | nil =>
    simp only [fieldAssignmentsValue, Option.some.injEq] at hvalue
    subst outEnv
    exact ⟨s, rfl, by simpa only [fieldAssignmentsWork, Nat.add_zero] using hpc,
      hregisters, rfl, rfl⟩
  | cons a rest ih =>
    rcases a with ⟨dst, e⟩
    simp only [fieldAssignmentsBound, max_le_iff] at hfresh
    rcases hfresh with ⟨hdst, heFresh, hrestFresh⟩
    cases heval : e.value env with
    | none => simp [fieldAssignmentsValue, heval] at hvalue
    | some v =>
      have htailValue : fieldAssignmentsValue rest (Function.update env dst v) = some outEnv := by
        simpa [fieldAssignmentsValue, heval] using hvalue
      have hheadValue : e.value s.registers = some v := by
        rw [FieldExpr.value_congr e s.registers env (by
          intro j hj
          exact hregisters j (lt_of_lt_of_le hj heFresh))]
        exact heval
      let block := fieldAssignmentCompile dst e before.length base
      let nextBefore := before ++ block
      let p := before ++ fieldAssignmentsCompile ((dst, e) :: rest) before.length base ++ after
      have hblockLen : block.length = e.size + 1 := fieldAssignmentCompile_length _ _ _ _
      have hnextLen : nextBefore.length = before.length + e.size + 1 := by
        simp only [nextBefore, List.length_append, hblockLen, Nat.add_assoc]
      obtain ⟨mid, heHead, hpHead, hfHead, hiHead, hmHead⟩ := fieldAssignment_correct
        dst e before (fieldAssignmentsCompile rest (before.length + e.size + 1) base ++ after)
        base s v hpc heFresh hheadValue
      have hfMid : ∀ j < base, mid.registers j = Function.update env dst v j := by
        intro j hj
        rw [hfHead j hj]
        by_cases hdstj : j = dst
        · subst j
          simp
        · simpa only [Function.update_of_ne hdstj] using hregisters j hj
      obtain ⟨final, heTail, hpTail, hfTail, hiTail, hmTail⟩ := ih nextBefore mid
        (Function.update env dst v) (by simpa only [hnextLen] using hpHead) hrestFresh hfMid htailValue
      have hheadExec : execute p (e.size + 1) s = some mid := by
        simpa only [p, fieldAssignmentsCompile, List.append_assoc] using heHead
      have htailExec : execute p (fieldAssignmentsWork rest) mid = some final := by
        simpa only [p, nextBefore, block, hnextLen, fieldAssignmentsCompile,
          List.append_assoc] using heTail
      refine ⟨final, ?_, ?_, hfTail, hiTail.trans hiHead, hmTail.trans hmHead⟩
      · rw [fieldAssignmentsWork, execute_add, hheadExec]
        exact htailExec
      · simpa only [hnextLen, fieldAssignmentsWork, Nat.add_assoc] using hpTail

/-- Eight old score fields, then the removed complex coefficient in registers
8,9 and the chosen real sign in register10. Scratch starts above all of them. -/
def cacheAdvanceAssignments : List (ℕ × FieldExpr) :=
  let add := FieldExpr.binary FieldOp.add
  let sub := FieldExpr.binary FieldOp.sub
  let mul := FieldExpr.binary FieldOp.mul
  let cr := FieldExpr.reg 8
  let ci := FieldExpr.reg 9
  let sigma := FieldExpr.reg 10
  let normc := add (mul cr cr) (mul ci ci)
  [(0, add (.reg 0) (mul sigma cr)),
   (1, add (.reg 1) (mul sigma ci)),
   (2, sub (.reg 2) normc),
   (3, sub (.reg 3) (sub (mul cr cr) (mul ci ci))),
   (4, sub (.reg 4) (mul (mul (.lit 2) cr) ci)),
   (5, sub (.reg 5) (mul normc normc))]

theorem cacheAdvanceAssignments_work : fieldAssignmentsWork cacheAdvanceAssignments = 58 := by rfl

theorem cacheAdvanceAssignments_bound : fieldAssignmentsBound cacheAdvanceAssignments = 11 := by rfl

noncomputable def cacheAdvancedRow (row : SignScoreRow) (c : ℂ) (sigma : ℝ) : SignScoreRow where
  z := row.z + (sigma : ℂ) * c
  S := row.S - Complex.normSq c
  T := row.T - c ^ 2
  U := row.U - (Complex.normSq c) ^ 2
  N := row.N
  weight := row.weight

noncomputable def cacheAdvanceInputRegisters (row : SignScoreRow) (c : ℂ) (sigma : ℝ) : ℕ → ℝ
  | 8 => c.re
  | 9 => c.im
  | 10 => sigma
  | r => row.registers r

noncomputable def cacheAdvanceOutputRegisters (env : ℕ → ℝ)
    (row : SignScoreRow) (c : ℂ) (sigma : ℝ) : ℕ → ℝ :=
  fun r => if r < 8 then (cacheAdvancedRow row c sigma).registers r else env r

theorem cacheAdvanceAssignments_value (env : ℕ → ℝ) (row : SignScoreRow) (c : ℂ) (sigma : ℝ)
    (hinputs : ∀ j < 11, env j = cacheAdvanceInputRegisters row c sigma j) :
    fieldAssignmentsValue cacheAdvanceAssignments env =
      some (cacheAdvanceOutputRegisters env row c sigma) := by
  simp [cacheAdvanceAssignments, fieldAssignmentsValue, FieldExpr.value, fieldOpValue]
  funext r
  by_cases hr : r < 8
  · interval_cases r <;>
      simp [cacheAdvanceOutputRegisters, cacheAdvancedRow, SignScoreRow.registers,
        scalarSignScoreRegisters, cacheAdvanceInputRegisters, hinputs, Complex.normSq_apply,
        pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  · have h0 : r ≠ 0 := by omega
    have h1 : r ≠ 1 := by omega
    have h2 : r ≠ 2 := by omega
    have h3 : r ≠ 3 := by omega
    have h4 : r ≠ 4 := by omega
    have h5 : r ≠ 5 := by omega
    simp [cacheAdvanceOutputRegisters, hr, h0, h1, h2, h3, h4, h5]

/-- A concrete, composable cache-row update with charged copies and arithmetic.
Registers 0..7 return the new row. Coefficient/sign and live caller registers
from 8 up to the scratch base are preserved, as are memory and all indices. -/
theorem cacheAdvance_block_correct (before after : Program) (base : ℕ) (s : MachineState)
    (row : SignScoreRow) (c : ℂ) (sigma : ℝ) (hpc : s.pc = before.length)
    (hfresh : 11 ≤ base)
    (hinputs : ∀ j < 11, s.registers j = cacheAdvanceInputRegisters row c sigma j) :
    ∃ s' : MachineState,
      execute (before ++ fieldAssignmentsCompile cacheAdvanceAssignments before.length base ++ after)
        58 s = some s' ∧ s'.pc = before.length + 58 ∧
      (∀ j < 8, s'.registers j = (cacheAdvancedRow row c sigma).registers j) ∧
      (∀ j, 8 ≤ j → j < base → s'.registers j = s.registers j) ∧
      s'.indices = s.indices ∧ s'.memory = s.memory := by
  obtain ⟨s', he, hp, hf, hi, hm⟩ := fieldAssignments_correct cacheAdvanceAssignments
    before after base s s.registers (cacheAdvanceOutputRegisters s.registers row c sigma)
    hpc (by simpa only [cacheAdvanceAssignments_bound] using hfresh)
    (fun _ _ => rfl) (cacheAdvanceAssignments_value s.registers row c sigma hinputs)
  refine ⟨s', ?_, ?_, ?_, ?_, hi, hm⟩
  · simpa only [cacheAdvanceAssignments_work] using he
  · simpa only [cacheAdvanceAssignments_work] using hp
  · intro j hj
    simpa only [cacheAdvanceOutputRegisters, hj, ite_true] using hf j (by omega)
  · intro j hj hbase
    simpa only [cacheAdvanceOutputRegisters, show ¬ j < 8 by omega, ite_false] using hf j hbase

def cacheAdvanceProgram : Program := fieldAssignmentsCompile cacheAdvanceAssignments 0 32 ++ [.halt]

theorem cacheAdvanceProgram_length : cacheAdvanceProgram.length = 59 := by
  simp [cacheAdvanceProgram, fieldAssignmentsCompile_length, cacheAdvanceAssignments_work]

theorem cacheAdvanceProgram_correct (s : MachineState) (hpc : s.pc = 0)
    (row : SignScoreRow) (c : ℂ) (sigma : ℝ)
    (hinputs : ∀ j < 11, s.registers j = cacheAdvanceInputRegisters row c sigma j) :
    ∃ s' : MachineState,
      execute cacheAdvanceProgram 58 s = some s' ∧ Halted cacheAdvanceProgram s' ∧
      (∀ j < 8, s'.registers j = (cacheAdvancedRow row c sigma).registers j) ∧
      (∀ j, 8 ≤ j → j < 32 → s'.registers j = s.registers j) ∧
      s'.indices = s.indices ∧ s'.memory = s.memory := by
  obtain ⟨s', he, hp, hf, hr, hi, hm⟩ := cacheAdvance_block_correct [] [.halt] 32 s
    row c sigma hpc (by omega) hinputs
  have hhalt : Halted cacheAdvanceProgram s' := by
    have hp' : s'.pc = 58 := by simpa using hp
    have hlen : (fieldAssignmentsCompile cacheAdvanceAssignments 0 32).length = 58 := by
      simp only [fieldAssignmentsCompile_length, cacheAdvanceAssignments_work]
    unfold Halted cacheAdvanceProgram
    rw [hp', ← hlen]
    exact instruction_at_prefix _ [] .halt
  exact ⟨s', by simpa only [List.length_nil, List.nil_append, cacheAdvanceProgram] using he,
    hhalt, hf, hr, hi, hm⟩

noncomputable def signMomentCacheRow {m : ℕ} (q : SignMomentCache m)
    (N γ : Fin m → ℝ) (i : Fin m) : SignScoreRow where
  z := q.z i
  S := q.S i
  T := q.T i
  U := q.U i
  N := N i
  weight := γ i

/-- The actual row arithmetic matches the previously verified cache semantics
for either Boolean sign, preserving the original N and weight. -/
theorem cacheAdvancedRow_matches_cache {m : ℕ} (q : SignMomentCache m)
    (N γ : Fin m → ℝ) (c : Fin m → ℂ) (i : Fin m) (positive : Bool) :
    cacheAdvancedRow (signMomentCacheRow q N γ i) (c i) (if positive then 1 else -1) =
      signMomentCacheRow (signMomentCacheAdvance q c positive) N γ i := by
  cases positive <;> simp [cacheAdvancedRow, signMomentCacheRow, signMomentCacheAdvance,
    sub_eq_add_neg]

/-! Actual memory reads, writes and cached-row load/update/store. -/

/-- Replace a finite contiguous memory interval; all other cells keep their
old values. This is a specification, not a new machine instruction. -/
noncomputable def memoryBlockWrite (memory : ℕ → ℝ) (start count : ℕ)
    (values : ℕ → ℝ) : ℕ → ℝ :=
  fun k => if start ≤ k ∧ k < start + count then values (k - start) else memory k

theorem memoryBlockWrite_zero (memory : ℕ → ℝ) (start : ℕ) (values : ℕ → ℝ) :
    memoryBlockWrite memory start 0 values = memory := by
  funext k
  have hnot : ¬ (start ≤ k ∧ k < start + 0) := by omega
  simp only [memoryBlockWrite, hnot, ite_false]

theorem memoryBlockWrite_succ (memory : ℕ → ℝ) (start count : ℕ) (values : ℕ → ℝ) :
    memoryBlockWrite memory start (count + 1) values =
      Function.update (memoryBlockWrite memory start count values) (start + count) (values count) := by
  funext k
  by_cases heq : k = start + count
  · subst k
    simp [memoryBlockWrite]
  · have hinterval : (start ≤ k ∧ k < start + (count + 1)) ↔
        (start ≤ k ∧ k < start + count) := by omega
    simp only [Function.update_of_ne heq, memoryBlockWrite, hinterval]

theorem memoryBlockWrite_inside (memory : ℕ → ℝ) (start count : ℕ) (values : ℕ → ℝ)
    (j : ℕ) (hj : j < count) :
    memoryBlockWrite memory start count values (start + j) = values j := by
  have hinside : start ≤ start + j ∧ start + j < start + count := by omega
  simp [memoryBlockWrite, hinside]

theorem memoryBlockWrite_outside (memory : ℕ → ℝ) (start count : ℕ) (values : ℕ → ℝ)
    (k : ℕ) (hk : k < start ∨ start + count ≤ k) :
    memoryBlockWrite memory start count values k = memory k := by
  have hnot : ¬ (start ≤ k ∧ k < start + count) := by omega
  simp only [memoryBlockWrite, hnot, ite_false]

noncomputable def storeRowPartial (s : MachineState) (start j : ℕ) : MachineState :=
  {s with
    pc := start + 2 * j
    indices := Function.update s.indices 3 (s.indices 3 + j)
    memory := memoryBlockWrite s.memory (s.indices 3) j s.registers}

/-- Actual two-instruction step in any caller program containing the specified
write and address increment. No macro or memory-copy instruction is assumed. -/
theorem storeRowPartial_pair (p : Program) (s : MachineState) (start j : ℕ)
    (h1 : s.indices 2 = 1)
    (hwrite : p[start + 2 * j]? = some (.write 3 j (start + 2 * j + 1)))
    (haddress : p[start + 2 * j + 1]? = some (.indexAdd 3 3 2 (start + 2 * (j + 1)))) :
    execute p 2 (storeRowPartial s start j) = some (storeRowPartial s start (j + 1)) := by
  have haddress' : p[start + (2 * j + 1)]? =
      some (.indexAdd 3 3 2 (start + 2 * (j + 1))) := by
    simpa only [Nat.add_assoc] using haddress
  rw [show storeRowPartial s start (j + 1) =
    {s with
      pc := start + 2 * (j + 1)
      indices := Function.update s.indices 3 (s.indices 3 + (j + 1))
      memory := Function.update (memoryBlockWrite s.memory (s.indices 3) j s.registers)
        (s.indices 3 + j) (s.registers j)} by
      simp only [storeRowPartial, memoryBlockWrite_succ]]
  simp [execute, step, storeRowPartial, hwrite, haddress', h1, Nat.add_assoc]

/-- A contiguous block of n ordinary writes and n address increments. The
program-location hypotheses are discharged by each concrete caller. -/
theorem storeRowPartial_execution (p : Program) (s : MachineState) (start count : ℕ)
    (h1 : s.indices 2 = 1)
    (hwrite : ∀ j < count, p[start + 2 * j]? = some (.write 3 j (start + 2 * j + 1)))
    (haddress : ∀ j < count, p[start + 2 * j + 1]? =
      some (.indexAdd 3 3 2 (start + 2 * (j + 1)))) :
    execute p (2 * count) (storeRowPartial s start 0) = some (storeRowPartial s start count) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have hprefix := ih (fun j hj => hwrite j (by omega)) (fun j hj => haddress j (by omega))
    rw [show 2 * (count + 1) = 2 * count + 2 by omega, execute_add, hprefix]
    exact storeRowPartial_pair p s start count h1 (hwrite count (by omega))
      (haddress count (by omega))

def storeRowProgram : Program := [
  .write 3 0 1, .indexAdd 3 3 2 2,
  .write 3 1 3, .indexAdd 3 3 2 4,
  .write 3 2 5, .indexAdd 3 3 2 6,
  .write 3 3 7, .indexAdd 3 3 2 8,
  .write 3 4 9, .indexAdd 3 3 2 10,
  .write 3 5 11, .indexAdd 3 3 2 12,
  .write 3 6 13, .indexAdd 3 3 2 14,
  .write 3 7 15, .indexAdd 3 3 2 16,
  .halt]

theorem storeRowProgram_length : storeRowProgram.length = 17 := by rfl

/-- The fixed eight-word writer has exactly sixteen valid transitions. It
preserves all real registers and every memory cell outside the destination
interval. Index3 advances by eight; other index registers are unchanged. -/
theorem storeRowProgram_correct (s : MachineState) (hpc : s.pc = 0) (h1 : s.indices 2 = 1) :
    ∃ s' : MachineState,
      execute storeRowProgram 16 s = some s' ∧ Halted storeRowProgram s' ∧
      s'.registers = s.registers ∧ s'.indices 3 = s.indices 3 + 8 ∧
      (∀ j, j ≠ 3 → s'.indices j = s.indices j) ∧
      (∀ j < 8, s'.memory (s.indices 3 + j) = s.registers j) ∧
      (∀ k, k < s.indices 3 ∨ s.indices 3 + 8 ≤ k → s'.memory k = s.memory k) := by
  have hw : ∀ j < 8, storeRowProgram[0 + 2 * j]? = some (.write 3 j (0 + 2 * j + 1)) := by
    intro j hj
    interval_cases j <;> rfl
  have ha : ∀ j < 8, storeRowProgram[0 + 2 * j + 1]? =
      some (.indexAdd 3 3 2 (0 + 2 * (j + 1))) := by
    intro j hj
    interval_cases j <;> rfl
  have hzero : storeRowPartial s 0 0 = s := by
    cases s
    simp_all [storeRowPartial, memoryBlockWrite_zero]
  refine ⟨storeRowPartial s 0 8, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simpa only [hzero] using storeRowPartial_execution storeRowProgram s 0 8 h1 hw ha
  · rfl
  · simp [storeRowPartial]
  · intro j hj
    simp [storeRowPartial, hj]
  · exact memoryBlockWrite_inside s.memory (s.indices 3) 8 s.registers
  · exact memoryBlockWrite_outside s.memory (s.indices 3) 8 s.registers

noncomputable def loadRowPartial (s : MachineState) (start j : ℕ) : MachineState :=
  {s with
    pc := start + 2 * j
    registers := fun r => if r < j then s.memory (s.indices 3 + r) else s.registers r
    indices := Function.update s.indices 3 (s.indices 3 + j)}

theorem loadRowPartial_pair (p : Program) (s : MachineState) (start j : ℕ)
    (h1 : s.indices 2 = 1)
    (hread : p[start + 2 * j]? = some (.read j 3 (start + 2 * j + 1)))
    (haddress : p[start + 2 * j + 1]? = some (.indexAdd 3 3 2 (start + 2 * (j + 1)))) :
    execute p 2 (loadRowPartial s start j) = some (loadRowPartial s start (j + 1)) := by
  have haddress' : p[start + (2 * j + 1)]? =
      some (.indexAdd 3 3 2 (start + 2 * (j + 1))) := by
    simpa only [Nat.add_assoc] using haddress
  have hregs : Function.update
      (fun r => if r < j then s.memory (s.indices 3 + r) else s.registers r)
      j (s.memory (s.indices 3 + j)) =
      (fun r => if r < j + 1 then s.memory (s.indices 3 + r) else s.registers r) := by
    funext r
    by_cases hr : r = j
    · subst r
      simp
    · by_cases hlt : r < j
      · simp [Function.update_of_ne hr, hlt, show r < j + 1 by omega]
      · simp [Function.update_of_ne hr, hlt, show ¬ r < j + 1 by omega]
  simp [execute, step, loadRowPartial, hread, haddress', h1, hregs, Nat.add_assoc]

theorem loadRowPartial_execution (p : Program) (s : MachineState) (start count : ℕ)
    (h1 : s.indices 2 = 1)
    (hread : ∀ j < count, p[start + 2 * j]? = some (.read j 3 (start + 2 * j + 1)))
    (haddress : ∀ j < count, p[start + 2 * j + 1]? =
      some (.indexAdd 3 3 2 (start + 2 * (j + 1)))) :
    execute p (2 * count) (loadRowPartial s start 0) = some (loadRowPartial s start count) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have hprefix := ih (fun j hj => hread j (by omega)) (fun j hj => haddress j (by omega))
    rw [show 2 * (count + 1) = 2 * count + 2 by omega, execute_add, hprefix]
    exact loadRowPartial_pair p s start count h1 (hread count (by omega))
      (haddress count (by omega))

def loadRowInstructions (start : ℕ) : Program := [
  .read 0 3 (start+1), .indexAdd 3 3 2 (start+2),
  .read 1 3 (start+3), .indexAdd 3 3 2 (start+4),
  .read 2 3 (start+5), .indexAdd 3 3 2 (start+6),
  .read 3 3 (start+7), .indexAdd 3 3 2 (start+8),
  .read 4 3 (start+9), .indexAdd 3 3 2 (start+10),
  .read 5 3 (start+11), .indexAdd 3 3 2 (start+12),
  .read 6 3 (start+13), .indexAdd 3 3 2 (start+14),
  .read 7 3 (start+15), .indexAdd 3 3 2 (start+16)]

def storeRowInstructions (start : ℕ) : Program := [
  .write 3 0 (start+1), .indexAdd 3 3 2 (start+2),
  .write 3 1 (start+3), .indexAdd 3 3 2 (start+4),
  .write 3 2 (start+5), .indexAdd 3 3 2 (start+6),
  .write 3 3 (start+7), .indexAdd 3 3 2 (start+8),
  .write 3 4 (start+9), .indexAdd 3 3 2 (start+10),
  .write 3 5 (start+11), .indexAdd 3 3 2 (start+12),
  .write 3 6 (start+13), .indexAdd 3 3 2 (start+14),
  .write 3 7 (start+15), .indexAdd 3 3 2 (start+16)]

def cacheMemoryRowPrefix : Program :=
  loadRowInstructions 0 ++ fieldAssignmentsCompile cacheAdvanceAssignments 16 32 ++
    [.indexSub 3 3 4 75]

def cacheMemoryRowProgram : Program :=
  cacheMemoryRowPrefix ++ storeRowInstructions 75 ++ [.halt]

theorem cacheMemoryRowProgram_length : cacheMemoryRowProgram.length = 92 := by
  simp [cacheMemoryRowProgram, cacheMemoryRowPrefix, loadRowInstructions, storeRowInstructions,
    fieldAssignmentsCompile_length, cacheAdvanceAssignments_work]

theorem cacheMemoryRowProgram_store_at (j : ℕ) (hj : j < 16) :
    cacheMemoryRowProgram[75 + j]? = (storeRowInstructions 75)[j]? := by
  have hlen : cacheMemoryRowPrefix.length = 75 := by
    simp [cacheMemoryRowPrefix, loadRowInstructions, fieldAssignmentsCompile_length,
      cacheAdvanceAssignments_work]
  unfold cacheMemoryRowProgram
  rw [List.append_assoc, List.getElem?_append_right (by rw [hlen]; omega), hlen]
  simp only [Nat.add_sub_cancel_left]
  exact List.getElem?_append_left (by simpa only [storeRowInstructions, List.length_cons,
    List.length_nil] using hj)

theorem cacheMemoryRowProgram_load_update (s : MachineState) (row : SignScoreRow)
    (c : ℂ) (sigma : ℝ) (hpc : s.pc = 0) (h1 : s.indices 2 = 1)
    (hcr : s.registers 8 = c.re) (hci : s.registers 9 = c.im) (hsigma : s.registers 10 = sigma)
    (hmem : ∀ j < 8, s.memory (s.indices 3 + j) = row.registers j) :
    ∃ updated : MachineState,
      execute cacheMemoryRowProgram 74 s = some updated ∧ updated.pc = 74 ∧
      (∀ j < 8, updated.registers j = (cacheAdvancedRow row c sigma).registers j) ∧
      (∀ j, 8 ≤ j → j < 32 → updated.registers j = s.registers j) ∧
      updated.indices = Function.update s.indices 3 (s.indices 3 + 8) ∧
      updated.memory = s.memory := by
  have hread : ∀ j < 8, cacheMemoryRowProgram[0 + 2 * j]? =
      some (.read j 3 (0 + 2 * j + 1)) := by
    intro j hj
    interval_cases j <;> rfl
  have haddress : ∀ j < 8, cacheMemoryRowProgram[0 + 2 * j + 1]? =
      some (.indexAdd 3 3 2 (0 + 2 * (j + 1))) := by
    intro j hj
    interval_cases j <;> rfl
  have hzero : loadRowPartial s 0 0 = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = 0 at hpc
      subst pc
      simp [loadRowPartial]
  let loaded := loadRowPartial s 0 8
  have heload : execute cacheMemoryRowProgram 16 s = some loaded := by
    simpa only [hzero] using loadRowPartial_execution cacheMemoryRowProgram s 0 8 h1 hread haddress
  have hinputs : ∀ j < 11, loaded.registers j = cacheAdvanceInputRegisters row c sigma j := by
    intro j hj
    by_cases hj8 : j < 8
    · simpa [loaded, loadRowPartial, hj8, cacheAdvanceInputRegisters,
        show j ≠ 8 by omega, show j ≠ 9 by omega, show j ≠ 10 by omega] using hmem j hj8
    · have hcases : j = 8 ∨ j = 9 ∨ j = 10 := by omega
      rcases hcases with rfl | rfl | rfl <;>
        simp [loaded, loadRowPartial, cacheAdvanceInputRegisters, hcr, hci, hsigma]
  obtain ⟨updated, heUpdate, hpUpdate, hrow, hframe, hiUpdate, hmUpdate⟩ :=
    cacheAdvance_block_correct (loadRowInstructions 0)
      ([.indexSub 3 3 4 75] ++ storeRowInstructions 75 ++ [.halt]) 32 loaded row c sigma
      rfl (by omega) hinputs
  have heupdate : execute cacheMemoryRowProgram 58 loaded = some updated := by
    simpa only [cacheMemoryRowProgram, cacheMemoryRowPrefix,
      show (loadRowInstructions 0).length = 16 by rfl, List.append_assoc] using heUpdate
  have heupdate' : execute cacheMemoryRowProgram 58 (loadRowPartial s 0 8) = some updated := heupdate
  refine ⟨updated, ?_, hpUpdate, hrow, ?_, hiUpdate, hmUpdate⟩
  · rw [show 74 = 16 + 58 by rfl, execute_add, heload]
    rw [Option.bind_some]
    exact heupdate'
  · intro j hj hbound
    simpa [loaded, loadRowPartial, show ¬ j < 8 by omega] using hframe j hj hbound

/-- One fixed program really loads, updates and stores a cache row. All eight
memory reads/writes, address increments, six assignments and the pointer rewind
are charged: 16+58+1+16=91 transitions. The coefficient and chosen sign are
supplied in registers8,9,10; index2=1 and index4=8 are caller constants. -/
theorem cacheMemoryRowProgram_correct (s : MachineState) (row : SignScoreRow)
    (c : ℂ) (sigma : ℝ) (hpc : s.pc = 0) (h1 : s.indices 2 = 1) (h8 : s.indices 4 = 8)
    (hcr : s.registers 8 = c.re) (hci : s.registers 9 = c.im) (hsigma : s.registers 10 = sigma)
    (hmem : ∀ j < 8, s.memory (s.indices 3 + j) = row.registers j) :
    ∃ s' : MachineState,
      execute cacheMemoryRowProgram 91 s = some s' ∧ Halted cacheMemoryRowProgram s' ∧
      (∀ j < 8, s'.memory (s.indices 3 + j) = (cacheAdvancedRow row c sigma).registers j) ∧
      (∀ k, k < s.indices 3 ∨ s.indices 3 + 8 ≤ k → s'.memory k = s.memory k) ∧
      (∀ j, 8 ≤ j → j < 32 → s'.registers j = s.registers j) ∧
      s'.indices 3 = s.indices 3 + 8 ∧
      (∀ j, j ≠ 3 → s'.indices j = s.indices j) := by
  obtain ⟨updated, hefirst, hpUpdated, hrow, hframe, hiUpdate, hmUpdate⟩ :=
    cacheMemoryRowProgram_load_update s row c sigma hpc h1 hcr hci hsigma hmem
  have hidx3 : updated.indices 3 = s.indices 3 + 8 := by
    simp [hiUpdate]
  have hidx2 : updated.indices 2 = 1 := by simpa [hiUpdate] using h1
  have hidx4 : updated.indices 4 = 8 := by simpa [hiUpdate] using h8
  have hreset : cacheMemoryRowProgram[74]? = some (.indexSub 3 3 4 75) := by
    have hlen : (loadRowInstructions 0 ++ fieldAssignmentsCompile cacheAdvanceAssignments 16 32).length = 74 := by
      simp [loadRowInstructions, fieldAssignmentsCompile_length, cacheAdvanceAssignments_work]
    simpa only [cacheMemoryRowProgram, cacheMemoryRowPrefix, ← hlen,
      List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using instruction_at_prefix
        (loadRowInstructions 0 ++ fieldAssignmentsCompile cacheAdvanceAssignments 16 32)
        (storeRowInstructions 75 ++ [.halt]) (.indexSub 3 3 4 75)
  let rewound : MachineState := {updated with
    pc := 75
    indices := Function.update updated.indices 3 (s.indices 3)}
  have hereset : execute cacheMemoryRowProgram 1 updated = some rewound := by
    simp [execute, step, hpUpdated, hreset, hidx3, hidx4, rewound]
  have hwrite : ∀ j < 8, cacheMemoryRowProgram[75 + 2 * j]? =
      some (.write 3 j (75 + 2 * j + 1)) := by
    intro j hj
    rw [cacheMemoryRowProgram_store_at _ (by omega)]
    interval_cases j <;> rfl
  have hstoreAddress : ∀ j < 8, cacheMemoryRowProgram[75 + 2 * j + 1]? =
      some (.indexAdd 3 3 2 (75 + 2 * (j + 1))) := by
    intro j hj
    rw [show 75 + 2 * j + 1 = 75 + (2 * j + 1) by omega,
      cacheMemoryRowProgram_store_at _ (by omega)]
    interval_cases j <;> rfl
  have hstoreZero : storeRowPartial rewound 75 0 = rewound := by
    simp [storeRowPartial, rewound, memoryBlockWrite_zero]
  let final := storeRowPartial rewound 75 8
  have hestore : execute cacheMemoryRowProgram 16 rewound = some final := by
    simpa only [hstoreZero] using storeRowPartial_execution cacheMemoryRowProgram rewound 75 8
      (by simpa [rewound] using hidx2) hwrite hstoreAddress
  have hesecond : execute cacheMemoryRowProgram (16 + 58 + 1) s = some rewound := by
    rw [execute_add, hefirst, Option.bind_some]
    exact hereset
  have heall : execute cacheMemoryRowProgram 91 s = some final := by
    rw [show 91 = (16 + 58 + 1) + 16 by rfl, execute_add, hesecond, Option.bind_some]
    exact hestore
  have hmOriginal : rewound.memory = s.memory := hmUpdate
  have hhalt : Halted cacheMemoryRowProgram final := by
    have hlen : (cacheMemoryRowPrefix ++ storeRowInstructions 75).length = 91 := by
      simp [cacheMemoryRowPrefix, loadRowInstructions, storeRowInstructions,
        fieldAssignmentsCompile_length, cacheAdvanceAssignments_work]
    unfold Halted
    change cacheMemoryRowProgram[91]? = some .halt
    rw [← hlen]
    exact instruction_at_prefix _ [] .halt
  refine ⟨final, heall, hhalt, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have h := memoryBlockWrite_inside rewound.memory (rewound.indices 3) 8 rewound.registers j hj
    simpa [final, storeRowPartial, rewound, hrow j hj] using h
  · intro k hk
    have h := memoryBlockWrite_outside rewound.memory (rewound.indices 3) 8 rewound.registers k
      (by simpa [rewound] using hk)
    simpa only [final, storeRowPartial, hmOriginal] using h
  · intro j hj hbound
    simpa [final, storeRowPartial, rewound] using hframe j hj hbound
  · simp [final, storeRowPartial, rewound]
  · intro j hj
    simp [final, storeRowPartial, rewound, hj, hiUpdate]

/-! Exact-cost subroutine relocation and caller control. -/

/-- Relocate only instruction addresses. Index literals and all data addresses
are unchanged. The unexecuted final halt may be replaced by caller control. -/
def relocateInstruction (offset : ℕ) (stop : Instruction) : Instruction → Instruction
  | .literal d q j => .literal d q (offset + j)
  | .copy d a j => .copy d a (offset + j)
  | .add d a b j => .add d a b (offset + j)
  | .sub d a b j => .sub d a b (offset + j)
  | .mul d a b j => .mul d a b (offset + j)
  | .div d a b j => .div d a b (offset + j)
  | .branchLT a b j k => .branchLT a b (offset + j) (offset + k)
  | .branchEQ a b j k => .branchEQ a b (offset + j) (offset + k)
  | .read d a j => .read d a (offset + j)
  | .write a v j => .write a v (offset + j)
  | .indexLiteral d v j => .indexLiteral d v (offset + j)
  | .indexAdd d a b j => .indexAdd d a b (offset + j)
  | .indexSub d a b j => .indexSub d a b (offset + j)
  | .indexMul d a b j => .indexMul d a b (offset + j)
  | .indexBranchLT a b j k => .indexBranchLT a b (offset + j) (offset + k)
  | .indexToReal d a j => .indexToReal d a (offset + j)
  | .halt => stop

noncomputable def relocateState (offset : ℕ) (s : MachineState) : MachineState :=
  {s with pc := offset + s.pc}

def embedProgram (before p after : Program) (stop : Instruction) : Program :=
  before ++ p.map (relocateInstruction before.length stop) ++ after

theorem embedProgram_instruction (before p after : Program) (stop i : Instruction)
    (j : ℕ) (hat : p[j]? = some i) :
    (embedProgram before p after stop)[before.length + j]? =
      some (relocateInstruction before.length stop i) := by
  have hj : j < p.length := (List.getElem?_eq_some_iff.mp hat).1
  unfold embedProgram
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hj), List.getElem?_map, hat]
  rfl

/-- Every successful ordinary instruction has exactly one successful relocated
counterpart. A halt cannot be executed in a successful source transition, so
replacing it with caller control does not affect this trace. -/
theorem embedProgram_step (before p after : Program) (stop : Instruction) (s s' : MachineState)
    (hs : step p s = some s') :
    step (embedProgram before p after stop) (relocateState before.length s) =
      some (relocateState before.length s') := by
  cases hat : p[s.pc]? with
  | none => simp [step, hat] at hs
  | some instruction =>
    have htarget := embedProgram_instruction before p after stop instruction s.pc hat
    cases instruction <;> simp [step, hat] at hs
    all_goals try split_ifs at hs
    all_goals try simp only [reduceCtorEq, Option.some.injEq] at hs
    all_goals try rcases hs with ⟨hzero, hs⟩
    all_goals try subst s'
    all_goals simp_all [step, relocateState, relocateInstruction]
    all_goals exact if_neg (not_lt_of_ge (by assumption))

/-- Successful subroutine prefixes embed at any static caller offset with exactly
the same transition count. Reaching a replaced halt additionally requires the
source-halt premise in `embedProgram_halt_target`; the caller then executes and
charges its replacement increment or continuation separately. -/
theorem embedProgram_execute (before p after : Program) (stop : Instruction)
    (t : ℕ) (s s' : MachineState) (he : execute p t s = some s') :
    execute (embedProgram before p after stop) t (relocateState before.length s) =
      some (relocateState before.length s') := by
  induction t generalizing s with
  | zero =>
    simp only [execute, Option.some.injEq] at he
    subst s'
    rfl
  | succ t ih =>
    cases hstep : step p s with
    | none => simp [execute, hstep] at he
    | some mid =>
      have htail : execute p t mid = some s' := by simpa only [execute, hstep, Option.bind_some] using he
      rw [execute, embedProgram_step before p after stop s mid hstep, Option.bind_some]
      exact ih mid htail

theorem embedProgram_halt_target (before p after : Program) (stop : Instruction)
    (s : MachineState) (hh : Halted p s) :
    (embedProgram before p after stop)[(relocateState before.length s).pc]? = some stop := by
  exact embedProgram_instruction before p after stop .halt s.pc hh

/-- The verified memory-row primitive is usable inside an arbitrary caller.
Its final halt is replaced by an actual caller instruction; that instruction
is reached after 91 transitions and is not included in the subroutine charge. -/
theorem cacheMemoryRow_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (row : SignScoreRow) (c : ℂ) (sigma : ℝ)
    (hpc : s.pc = before.length) (h1 : s.indices 2 = 1) (h8 : s.indices 4 = 8)
    (hcr : s.registers 8 = c.re) (hci : s.registers 9 = c.im) (hsigma : s.registers 10 = sigma)
    (hmem : ∀ j < 8, s.memory (s.indices 3 + j) = row.registers j) :
    ∃ s' : MachineState,
      execute (embedProgram before cacheMemoryRowProgram after stop) 91 s = some s' ∧
      (embedProgram before cacheMemoryRowProgram after stop)[s'.pc]? = some stop ∧
      (∀ j < 8, s'.memory (s.indices 3 + j) = (cacheAdvancedRow row c sigma).registers j) ∧
      (∀ k, k < s.indices 3 ∨ s.indices 3 + 8 ≤ k → s'.memory k = s.memory k) ∧
      (∀ j, 8 ≤ j → j < 32 → s'.registers j = s.registers j) ∧
      s'.indices 3 = s.indices 3 + 8 ∧
      (∀ j, j ≠ 3 → s'.indices j = s.indices j) := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨final, he, hh, hr, hm, hf, hp, hi⟩ :=
    cacheMemoryRowProgram_correct source row c sigma rfl h1 h8 hcr hci hsigma hmem
  have hstart : relocateState before.length source = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, source]
  refine ⟨relocateState before.length final, ?_, ?_, hr, hm, hf, hp, hi⟩
  · simpa only [hstart] using embedProgram_execute before cacheMemoryRowProgram after stop 91 source final he
  · exact embedProgram_halt_target before cacheMemoryRowProgram after stop final hh

/-- A counted loop may use a relocated subroutine's replacement halt as its
increment. The body must prove both its actual trace and the fetched increment
instruction. Its return program counter need not be assumed in advance. -/
theorem countedLoop_execution_at (p : Program) (counter limit one header body exit N C : ℕ)
    (hdifferentLimit : counter ≠ limit) (hdifferentOne : counter ≠ one)
    (hguard : p[header]? = some (.indexBranchLT counter limit body exit))
    (Inv : ℕ → MachineState → Prop)
    (hbody : ∀ (j : ℕ) (s : MachineState), j < N → s.pc = header →
      s.indices counter = j → s.indices limit = N → s.indices one = 1 → Inv j s →
      ∃ (t : ℕ) (s' : MachineState),
        execute p t {s with pc := body} = some s' ∧ t ≤ C ∧
        p[s'.pc]? = some (.indexAdd counter counter one header) ∧
        s'.indices counter = j ∧ s'.indices limit = N ∧ s'.indices one = 1 ∧
        Inv (j + 1) (countedLoopBump s' counter one header))
    (remaining j : ℕ) (s : MachineState) (hcount : j + remaining = N)
    (hpc : s.pc = header) (hj : s.indices counter = j)
    (hN : s.indices limit = N) (h1 : s.indices one = 1) (hInv : Inv j s) :
    ∃ (t : ℕ) (s' : MachineState),
      execute p t s = some s' ∧ s'.pc = exit ∧ s'.indices counter = N ∧
      s'.indices limit = N ∧ s'.indices one = 1 ∧
      Inv N {s' with pc := header} ∧ t ≤ remaining * (C + 2) + 1 := by
  induction remaining generalizing j s with
  | zero =>
    have hjN : j = N := by omega
    rw [hjN] at hj hInv
    let final : MachineState := {s with pc := exit}
    refine ⟨1, final, ?_, rfl, hj, hN, h1, ?_, by omega⟩
    · simp [execute, step, hpc, hguard, hj, hN, final]
    · have hback : {final with pc := header} = s := by
        cases s
        simp_all [final]
      rw [hback]
      exact hInv
  | succ remaining ih =>
    have hjlt : j < N := by omega
    obtain ⟨tb, sb, heBody, hcBody, hatBody, hjBody, hnBody, h1Body, hInvBody⟩ :=
      hbody j s hjlt hpc hj hN h1 hInv
    have heGuard : execute p 1 s = some {s with pc := body} := by
      simp [execute, step, hpc, hguard, hj, hN, hjlt]
    have heIncrement : execute p 1 sb = some (countedLoopBump sb counter one header) := by
      simp [execute, step, hatBody, countedLoopBump]
    let next := countedLoopBump sb counter one header
    have hnextCounter : next.indices counter = j + 1 := by
      simp [next, countedLoopBump, hjBody, h1Body]
    have hnextLimit : next.indices limit = N := by
      simpa [next, countedLoopBump, Ne.symm hdifferentLimit] using hnBody
    have hnextOne : next.indices one = 1 := by
      simpa [next, countedLoopBump, Ne.symm hdifferentOne] using h1Body
    obtain ⟨t, s', he, hp, hc, hn, ho, hi, hcost⟩ := ih (j + 1) next (by omega) rfl
      hnextCounter hnextLimit hnextOne hInvBody
    refine ⟨1 + tb + 1 + t, s', ?_, hp, hc, hn, ho, hi, ?_⟩
    · rw [execute_add, execute_add, execute_add, heGuard]
      simpa [heBody, heIncrement] using he
    · calc
        1 + tb + 1 + t ≤ 1 + C + 1 + (remaining * (C + 2) + 1) := by omega
        _ = (remaining + 1) * (C + 2) + 1 := by ring

/-! Uniform population cache update with coefficient fetching. -/

def populationCachePrefix : Program := [
  .indexLiteral 1 0 1,
  .indexLiteral 2 1 2,
  .indexLiteral 4 8 3,
  .indexLiteral 3 0 4,
  .indexMul 5 0 4 5,
  .indexBranchLT 1 0 6 102,
  .read 8 5 7,
  .indexAdd 5 5 2 8,
  .read 9 5 9,
  .indexAdd 5 5 2 10]

/-- Cache words occupy [0,8m), followed by the current m complex coefficients.
Index0 supplies m and real register10 supplies the chosen common sign. All code,
including the relocated row primitive, is fixed independently of m and data. -/
def populationCacheProgram : Program :=
  embedProgram populationCachePrefix cacheMemoryRowProgram [.halt] (.indexAdd 1 1 2 5)

theorem populationCacheProgram_length : populationCacheProgram.length = 103 := by
  simp [populationCacheProgram, embedProgram, populationCachePrefix, cacheMemoryRowProgram_length]

theorem populationCacheProgram_prefix (j : ℕ) (hj : j < 10) :
    populationCacheProgram[j]? = populationCachePrefix[j]? := by
  unfold populationCacheProgram embedProgram
  rw [List.append_assoc]
  exact List.getElem?_append_left (by simpa only [populationCachePrefix, List.length_cons,
    List.length_nil] using hj)

theorem populationCacheProgram_halt : populationCacheProgram[102]? = some .halt := by
  have hlen : (populationCachePrefix ++
      cacheMemoryRowProgram.map (relocateInstruction populationCachePrefix.length (.indexAdd 1 1 2 5))).length = 102 := by
    simp [populationCachePrefix, cacheMemoryRowProgram_length]
  simpa only [populationCacheProgram, embedProgram, ← hlen] using instruction_at_prefix
    (populationCachePrefix ++
      cacheMemoryRowProgram.map (relocateInstruction populationCachePrefix.length (.indexAdd 1 1 2 5))) [] .halt

noncomputable def populationCoeffReady (s : MachineState) (c : ℂ) : MachineState :=
  {s with
    pc := 10
    registers := Function.update (Function.update s.registers 8 c.re) 9 c.im
    indices := Function.update s.indices 5 (s.indices 5 + 2)}

theorem populationCacheProgram_coefficients (s : MachineState) (c : ℂ)
    (hpc : s.pc = 6) (h1 : s.indices 2 = 1)
    (hcr : s.memory (s.indices 5) = c.re) (hci : s.memory (s.indices 5 + 1) = c.im) :
    execute populationCacheProgram 4 s = some (populationCoeffReady s c) := by
  simp [execute, step, populationCacheProgram_prefix, populationCachePrefix, hpc, h1,
    hcr, hci, populationCoeffReady, Nat.add_assoc]

/-- A population-loop body really fetches its coefficient, advances its
coefficient pointer, and uses the 91-transition stored cache update. Its
replacement halt is the caller's index increment, not an unproved subroutine. -/
theorem populationCacheProgram_body (s : MachineState) (row : SignScoreRow)
    (c : ℂ) (sigma : ℝ) (hpc : s.pc = 6) (h1 : s.indices 2 = 1)
    (h8 : s.indices 4 = 8) (hsigma : s.registers 10 = sigma)
    (hcr : s.memory (s.indices 5) = c.re) (hci : s.memory (s.indices 5 + 1) = c.im)
    (hmem : ∀ j < 8, s.memory (s.indices 3 + j) = row.registers j) :
    ∃ s' : MachineState,
      execute populationCacheProgram 95 s = some s' ∧
      populationCacheProgram[s'.pc]? = some (.indexAdd 1 1 2 5) ∧
      (∀ j < 8, s'.memory (s.indices 3 + j) = (cacheAdvancedRow row c sigma).registers j) ∧
      (∀ k, k < s.indices 3 ∨ s.indices 3 + 8 ≤ k → s'.memory k = s.memory k) ∧
      (∀ j, 10 ≤ j → j < 32 → s'.registers j = s.registers j) ∧
      s'.indices 3 = s.indices 3 + 8 ∧ s'.indices 5 = s.indices 5 + 2 ∧
      (∀ j, j ≠ 3 → j ≠ 5 → s'.indices j = s.indices j) := by
  let ready := populationCoeffReady s c
  have heCoeff := populationCacheProgram_coefficients s c hpc h1 hcr hci
  obtain ⟨final, heRow, hstop, hr, hm, hf, hp, hi⟩ :=
    cacheMemoryRow_in_caller populationCachePrefix [.halt] (.indexAdd 1 1 2 5) ready row c sigma
      rfl (by simpa [ready, populationCoeffReady] using h1)
      (by simpa [ready, populationCoeffReady] using h8)
      (by simp [ready, populationCoeffReady]) (by simp [ready, populationCoeffReady])
      (by simpa [ready, populationCoeffReady] using hsigma) (by
        simpa [ready, populationCoeffReady] using hmem)
  have heRow' : execute populationCacheProgram 91 (populationCoeffReady s c) = some final := heRow
  refine ⟨final, ?_, hstop, hr, hm, ?_, hp, ?_, ?_⟩
  · rw [show 95 = 4 + 91 by rfl, execute_add, heCoeff, Option.bind_some]
    exact heRow'
  · intro j hj hbound
    have h := hf j (by omega) hbound
    simpa [ready, populationCoeffReady, show j ≠ 8 by omega, show j ≠ 9 by omega] using h
  · simpa [ready, populationCoeffReady] using hi 5 (by omega)
  · intro j hj3 hj5
    simpa [ready, populationCoeffReady, hj5] using hi j hj3

noncomputable def populationCacheInvariant (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℂ) (sigma : ℝ) (memory : ℕ → ℝ) (j : ℕ) (s : MachineState) : Prop :=
  s.indices 3 = 8 * j ∧ s.indices 5 = 8 * m + 2 * j ∧ s.indices 4 = 8 ∧
    s.registers 10 = sigma ∧
    (∀ i < m, ∀ r < 8, s.memory (8 * i + r) =
      if i < j then (cacheAdvancedRow (rows i) (coeffs i) sigma).registers r else (rows i).registers r) ∧
    (∀ k, 8 * m ≤ k → s.memory k = memory k)

theorem populationCacheProgram_loop (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℂ) (sigma : ℝ) (memory : ℕ → ℝ)
    (hcoeffs : ∀ i < m, memory (8 * m + 2 * i) = (coeffs i).re ∧
      memory (8 * m + 2 * i + 1) = (coeffs i).im)
    (s : MachineState) (hpc : s.pc = 5) (hm : s.indices 0 = m)
    (hzero : s.indices 1 = 0) (h1 : s.indices 2 = 1)
    (hInv : populationCacheInvariant m rows coeffs sigma memory 0 s) :
    ∃ (t : ℕ) (s' : MachineState),
      execute populationCacheProgram t s = some s' ∧ Halted populationCacheProgram s' ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) =
        (cacheAdvancedRow (rows i) (coeffs i) sigma).registers r) ∧
      (∀ k, 8 * m ≤ k → s'.memory k = memory k) ∧ t ≤ 97 * m + 1 := by
  have hguard : populationCacheProgram[5]? = some (.indexBranchLT 1 0 6 102) := by
    rw [populationCacheProgram_prefix _ (by omega)]
    rfl
  have hbody : ∀ (j : ℕ) (a : MachineState), j < m → a.pc = 5 →
      a.indices 1 = j → a.indices 0 = m → a.indices 2 = 1 →
      populationCacheInvariant m rows coeffs sigma memory j a →
      ∃ (t : ℕ) (b : MachineState),
        execute populationCacheProgram t {a with pc := 6} = some b ∧ t ≤ 95 ∧
        populationCacheProgram[b.pc]? = some (.indexAdd 1 1 2 5) ∧
        b.indices 1 = j ∧ b.indices 0 = m ∧ b.indices 2 = 1 ∧
        populationCacheInvariant m rows coeffs sigma memory (j + 1) (countedLoopBump b 1 2 5) := by
    intro j a hj hp hc hl ho hi
    rcases hi with ⟨hPointer, hCoeffPointer, hEight, hSigma, hRows, hOutside⟩
    have hcr : a.memory (a.indices 5) = (coeffs j).re := by
      rw [hCoeffPointer, hOutside _ (by omega)]
      exact (hcoeffs j hj).1
    have hci : a.memory (a.indices 5 + 1) = (coeffs j).im := by
      rw [hCoeffPointer, hOutside _ (by omega)]
      exact (hcoeffs j hj).2
    have hrow : ∀ r < 8, ({a with pc := 6} : MachineState).memory
        (({a with pc := 6} : MachineState).indices 3 + r) = (rows j).registers r := by
      intro r hr
      change a.memory (a.indices 3 + r) = _
      rw [hPointer]
      simpa only [lt_self_iff_false, ite_false] using hRows j hj r hr
    obtain ⟨b, he, hstop, hStored, hUnchanged, hRegisters, hPointerB, hCoeffB, hIndices⟩ :=
      populationCacheProgram_body {a with pc := 6} (rows j) (coeffs j) sigma rfl ho
        hEight hSigma hcr hci hrow
    refine ⟨95, b, he, le_rfl, hstop, ?_, ?_, ?_, ?_⟩
    · exact (hIndices 1 (by omega) (by omega)).trans hc
    · exact (hIndices 0 (by omega) (by omega)).trans hl
    · exact (hIndices 2 (by omega) (by omega)).trans ho
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · change Function.update b.indices 1 (b.indices 1 + b.indices 2) 3 = _
        simp only [Function.update_of_ne (by omega : (3 : ℕ) ≠ 1)]
        rw [hPointerB, hPointer]
        omega
      · change Function.update b.indices 1 (b.indices 1 + b.indices 2) 5 = _
        simp only [Function.update_of_ne (by omega : (5 : ℕ) ≠ 1)]
        rw [hCoeffB, hCoeffPointer]
        omega
      · change Function.update b.indices 1 (b.indices 1 + b.indices 2) 4 = _
        simp only [Function.update_of_ne (by omega : (4 : ℕ) ≠ 1)]
        exact (hIndices 4 (by omega) (by omega)).trans hEight
      · exact (hRegisters 10 le_rfl (by omega)).trans hSigma
      · intro i hi r hr
        change b.memory (8 * i + r) = _
        by_cases hij : i = j
        · subst i
          simpa [hPointer] using hStored r hr
        · have hout : 8 * i + r < a.indices 3 ∨ a.indices 3 + 8 ≤ 8 * i + r := by
            rw [hPointer]
            omega
          rw [hUnchanged _ hout]
          have hcompare : (i < j + 1) ↔ (i < j) := by omega
          simpa only [hcompare] using hRows i hi r hr
      · intro k hk
        change b.memory k = _
        have hout : a.indices 3 + 8 ≤ k := by rw [hPointer]; omega
        exact (hUnchanged k (Or.inr hout)).trans (hOutside k hk)
  obtain ⟨t, s', he, hp, hc, hl, ho, hi, ht⟩ := countedLoop_execution_at
    populationCacheProgram 1 0 2 5 6 102 m 95 (by omega) (by omega) hguard
    (populationCacheInvariant m rows coeffs sigma memory) hbody m 0 s (by omega)
    hpc hzero hm h1 hInv
  rcases hi with ⟨hPointer, hCoeffPointer, hEight, hSigma, hRows, hOutside⟩
  refine ⟨t, s', he, ?_, ?_, hOutside, by omega⟩
  · simpa only [Halted, hp] using populationCacheProgram_halt
  · intro i hi r hr
    simpa only [hi, ite_true] using hRows i hi r hr

noncomputable def populationCacheReady (s : MachineState) (m : ℕ) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 1 0) 2 1) 4 8) 3 0) 5 (8 * m)}

theorem populationCacheProgram_setup (s : MachineState) (m : ℕ)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) :
    execute populationCacheProgram 5 s = some (populationCacheReady s m) := by
  simp [execute, step, populationCacheProgram_prefix, populationCachePrefix, hpc, hm,
    populationCacheReady, Nat.mul_comm]

/-- One uniform program updates all m cached rows for a supplied chosen sign,
including coefficient fetching and every setup/loop/address instruction. It
preserves the coefficient table and every cell beyond the cache. No sign choice
or outer coordinate loop is asserted by this one-population update theorem. -/
theorem populationCacheProgram_correct (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℂ) (sigma : ℝ) (s : MachineState)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hsigma : s.registers 10 = sigma)
    (hrows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r)
    (hcoeffs : ∀ i < m, s.memory (8 * m + 2 * i) = (coeffs i).re ∧
      s.memory (8 * m + 2 * i + 1) = (coeffs i).im) :
    ∃ (t : ℕ) (s' : MachineState),
      execute populationCacheProgram t s = some s' ∧ Halted populationCacheProgram s' ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) =
        (cacheAdvancedRow (rows i) (coeffs i) sigma).registers r) ∧
      (∀ k, 8 * m ≤ k → s'.memory k = s.memory k) ∧ t ≤ 97 * m + 6 := by
  have hInv : populationCacheInvariant m rows coeffs sigma s.memory 0 (populationCacheReady s m) := by
    refine ⟨by simp [populationCacheReady], by simp [populationCacheReady],
      by simp [populationCacheReady], hsigma, ?_, fun _ _ => rfl⟩
    intro i hi r hr
    simpa only [populationCacheReady, Nat.not_lt_zero, ite_false] using hrows i hi r hr
  obtain ⟨t, s', he, hh, hr, hout, ht⟩ := populationCacheProgram_loop m rows coeffs sigma s.memory hcoeffs
    (populationCacheReady s m) rfl (by simpa [populationCacheReady] using hm)
    (by simp [populationCacheReady]) (by simp [populationCacheReady]) hInv
  refine ⟨5 + t, s', ?_, hh, hr, hout, by omega⟩
  rw [execute_add, populationCacheProgram_setup s m hpc hm, Option.bind_some]
  exact he

/-! Moment-preserving stored candidate shifts. -/

/-- Only the partial complex sum changes. The remaining moments, original
normalizer and weight remain fixed during plus/minus candidate comparison. -/
noncomputable def cacheShiftedRow (row : SignScoreRow) (c : ℂ) (sigma : ℝ) : SignScoreRow :=
  {row with z := row.z + (sigma : ℂ) * c}

def cacheShiftAssignments : List (ℕ × FieldExpr) :=
  let add := FieldExpr.binary FieldOp.add
  let mul := FieldExpr.binary FieldOp.mul
  [(0, add (.reg 0) (mul (.reg 10) (.reg 8))),
   (1, add (.reg 1) (mul (.reg 10) (.reg 9)))]

theorem cacheShiftAssignments_work : fieldAssignmentsWork cacheShiftAssignments = 12 := by rfl

theorem cacheShiftAssignments_bound : fieldAssignmentsBound cacheShiftAssignments = 11 := by rfl

noncomputable def cacheShiftOutputRegisters (env : ℕ → ℝ) (z c : ℂ) (sigma : ℝ) : ℕ → ℝ
  | 0 => (z + (sigma : ℂ) * c).re
  | 1 => (z + (sigma : ℂ) * c).im
  | j => env j

theorem cacheShiftAssignments_value (env : ℕ → ℝ) (z c : ℂ) (sigma : ℝ)
    (hzr : env 0 = z.re) (hzi : env 1 = z.im)
    (hcr : env 8 = c.re) (hci : env 9 = c.im) (hsigma : env 10 = sigma) :
    fieldAssignmentsValue cacheShiftAssignments env = some (cacheShiftOutputRegisters env z c sigma) := by
  simp [cacheShiftAssignments, fieldAssignmentsValue, FieldExpr.value, fieldOpValue,
    hzr, hzi, hcr, hci, hsigma]
  funext r
  by_cases h0 : r = 0
  · subst r
    simp [cacheShiftOutputRegisters, Complex.mul_re]
  · by_cases h1 : r = 1
    · subst r
      simp [cacheShiftOutputRegisters, Complex.mul_im]
    · simp [cacheShiftOutputRegisters, h0, h1]

theorem cacheShift_block_correct (before after : Program) (base : ℕ) (s : MachineState)
    (z c : ℂ) (sigma : ℝ) (hpc : s.pc = before.length) (hfresh : 11 ≤ base)
    (hzr : s.registers 0 = z.re) (hzi : s.registers 1 = z.im)
    (hcr : s.registers 8 = c.re) (hci : s.registers 9 = c.im) (hsigma : s.registers 10 = sigma) :
    ∃ s' : MachineState,
      execute (before ++ fieldAssignmentsCompile cacheShiftAssignments before.length base ++ after) 12 s = some s' ∧
      s'.pc = before.length + 12 ∧
      s'.registers 0 = (z + (sigma : ℂ) * c).re ∧
      s'.registers 1 = (z + (sigma : ℂ) * c).im ∧
      (∀ j, 2 ≤ j → j < base → s'.registers j = s.registers j) ∧
      s'.indices = s.indices ∧ s'.memory = s.memory := by
  obtain ⟨s', he, hp, hf, hi, hm⟩ := fieldAssignments_correct cacheShiftAssignments before after base
    s s.registers (cacheShiftOutputRegisters s.registers z c sigma) hpc
    (by simpa only [cacheShiftAssignments_bound] using hfresh) (fun _ _ => rfl)
    (cacheShiftAssignments_value s.registers z c sigma hzr hzi hcr hci hsigma)
  refine ⟨s', ?_, ?_, hf 0 (by omega), hf 1 (by omega), ?_, hi, hm⟩
  · simpa only [cacheShiftAssignments_work] using he
  · simpa only [cacheShiftAssignments_work] using hp
  · intro j hj hbound
    simpa [cacheShiftOutputRegisters, show j ≠ 0 by omega, show j ≠ 1 by omega] using hf j hbound

def shiftRowPrefix : Program := [
  .read 0 3 1, .indexAdd 3 3 2 2,
  .read 1 3 3, .indexSub 3 3 2 4]

def shiftRowSuffix : Program := [
  .write 3 0 17, .indexAdd 3 3 2 18,
  .write 3 1 19, .indexAdd 3 3 2 20,
  .indexAdd 3 3 6 21, .halt]

def shiftRowProgram : Program :=
  shiftRowPrefix ++ fieldAssignmentsCompile cacheShiftAssignments 4 32 ++ shiftRowSuffix

theorem shiftRowProgram_length : shiftRowProgram.length = 22 := by
  simp [shiftRowProgram, shiftRowPrefix, shiftRowSuffix, fieldAssignmentsCompile_length,
    cacheShiftAssignments_work]

theorem shiftRowProgram_prefix (j : ℕ) (hj : j < 4) :
    shiftRowProgram[j]? = shiftRowPrefix[j]? := by
  unfold shiftRowProgram
  rw [List.append_assoc]
  exact List.getElem?_append_left (by simpa only [shiftRowPrefix, List.length_cons,
    List.length_nil] using hj)

theorem shiftRowProgram_suffix (j : ℕ) (hj : j < 6) :
    shiftRowProgram[16 + j]? = shiftRowSuffix[j]? := by
  have hlen : (shiftRowPrefix ++ fieldAssignmentsCompile cacheShiftAssignments 4 32).length = 16 := by
    simp [shiftRowPrefix, fieldAssignmentsCompile_length, cacheShiftAssignments_work]
  unfold shiftRowProgram
  rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
  simp

noncomputable def shiftRowLoaded (s : MachineState) (z : ℂ) : MachineState :=
  {s with
    pc := 4
    registers := Function.update (Function.update s.registers 0 z.re) 1 z.im}

theorem shiftRowProgram_load (s : MachineState) (z : ℂ) (hpc : s.pc = 0)
    (h1 : s.indices 2 = 1) (hzr : s.memory (s.indices 3) = z.re)
    (hzi : s.memory (s.indices 3 + 1) = z.im) :
    execute shiftRowProgram 4 s = some (shiftRowLoaded s z) := by
  simp [execute, step, shiftRowProgram_prefix, shiftRowPrefix, hpc, h1, hzr, hzi, shiftRowLoaded]

/-- Only the two stored words of z are changed. Remaining moments, normalizers,
weights and every other memory cell are untouched. The row pointer advances
eight, using caller constants index2=1 and index6=6. All 21 transitions are real
instructions; the final halt is observed in entry22. -/
theorem shiftRowProgram_correct (s : MachineState) (z c : ℂ) (sigma : ℝ)
    (hpc : s.pc = 0) (h1 : s.indices 2 = 1) (h6 : s.indices 6 = 6)
    (hzr : s.memory (s.indices 3) = z.re) (hzi : s.memory (s.indices 3 + 1) = z.im)
    (hcr : s.registers 8 = c.re) (hci : s.registers 9 = c.im) (hsigma : s.registers 10 = sigma) :
    ∃ s' : MachineState,
      execute shiftRowProgram 21 s = some s' ∧ Halted shiftRowProgram s' ∧
      s'.memory (s.indices 3) = (z + (sigma : ℂ) * c).re ∧
      s'.memory (s.indices 3 + 1) = (z + (sigma : ℂ) * c).im ∧
      (∀ k, k < s.indices 3 ∨ s.indices 3 + 2 ≤ k → s'.memory k = s.memory k) ∧
      (∀ j, 2 ≤ j → j < 32 → s'.registers j = s.registers j) ∧
      s'.indices 3 = s.indices 3 + 8 ∧ (∀ j, j ≠ 3 → s'.indices j = s.indices j) := by
  let loaded := shiftRowLoaded s z
  have heLoad := shiftRowProgram_load s z hpc h1 hzr hzi
  obtain ⟨updated, heUpdate, hpUpdate, hzr', hzi', hf, hi, hm⟩ :=
    cacheShift_block_correct shiftRowPrefix shiftRowSuffix 32 loaded z c sigma rfl (by omega)
      (by simp [loaded, shiftRowLoaded]) (by simp [loaded, shiftRowLoaded])
      (by simpa [loaded, shiftRowLoaded] using hcr) (by simpa [loaded, shiftRowLoaded] using hci)
      (by simpa [loaded, shiftRowLoaded] using hsigma)
  have heUpdate' : execute shiftRowProgram 12 (shiftRowLoaded s z) = some updated := by
    simpa only [shiftRowProgram, show shiftRowPrefix.length = 4 by rfl] using heUpdate
  have hp : updated.pc = 16 := hpUpdate
  have hOne : updated.indices 2 = 1 := hi ▸ h1
  have hSix : updated.indices 6 = 6 := hi ▸ h6
  have hwrite : ∀ j < 2, shiftRowProgram[16 + 2 * j]? = some (.write 3 j (16 + 2 * j + 1)) := by
    intro j hj
    rw [shiftRowProgram_suffix _ (by omega)]
    interval_cases j <;> rfl
  have haddress : ∀ j < 2, shiftRowProgram[16 + 2 * j + 1]? =
      some (.indexAdd 3 3 2 (16 + 2 * (j + 1))) := by
    intro j hj
    rw [show 16 + 2 * j + 1 = 16 + (2 * j + 1) by omega,
      shiftRowProgram_suffix _ (by omega)]
    interval_cases j <;> rfl
  have hzero : storeRowPartial updated 16 0 = updated := by
    cases updated with
    | mk pc registers indices memory =>
      change pc = 16 at hp
      subst pc
      simp [storeRowPartial, memoryBlockWrite_zero]
  let stored := storeRowPartial updated 16 2
  have heStore : execute shiftRowProgram 4 updated = some stored := by
    simpa only [hzero] using storeRowPartial_execution shiftRowProgram updated 16 2 hOne hwrite haddress
  have hpadding : shiftRowProgram[20]? = some (.indexAdd 3 3 6 21) := by
    simpa only [shiftRowSuffix, List.getElem?_cons_succ, List.getElem?_cons_zero] using
      shiftRowProgram_suffix 4 (by omega)
  let final : MachineState := {stored with
    pc := 21
    indices := Function.update stored.indices 3 (s.indices 3 + 8)}
  have hePad : execute shiftRowProgram 1 stored = some final := by
    simp [execute, step, stored, storeRowPartial, hpadding, hi, loaded, shiftRowLoaded, h6, final,
      Nat.add_assoc]
  have heFirst : execute shiftRowProgram 16 s = some updated := by
    rw [show 16 = 4 + 12 by rfl, execute_add, heLoad, Option.bind_some]
    exact heUpdate'
  have heSecond : execute shiftRowProgram 20 s = some stored := by
    rw [show 20 = 16 + 4 by rfl, execute_add, heFirst, Option.bind_some]
    exact heStore
  have heAll : execute shiftRowProgram 21 s = some final := by
    rw [show 21 = 20 + 1 by rfl, execute_add, heSecond, Option.bind_some]
    exact hePad
  have hhalt : Halted shiftRowProgram final := by
    simpa only [Halted, final, shiftRowSuffix, List.getElem?_cons_succ, List.getElem?_cons_zero] using
      shiftRowProgram_suffix 5 (by omega)
  refine ⟨final, heAll, hhalt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := memoryBlockWrite_inside updated.memory (updated.indices 3) 2 updated.registers 0 (by omega)
    simpa [final, stored, storeRowPartial, hi, loaded, shiftRowLoaded, hzr'] using h
  · have h := memoryBlockWrite_inside updated.memory (updated.indices 3) 2 updated.registers 1 (by omega)
    simpa [final, stored, storeRowPartial, hi, loaded, shiftRowLoaded, hzi'] using h
  · intro k hk
    have h := memoryBlockWrite_outside updated.memory (updated.indices 3) 2 updated.registers k
      (by simpa [hi, loaded, shiftRowLoaded] using hk)
    simpa only [final, stored, storeRowPartial, hm, loaded, shiftRowLoaded] using h
  · intro j hj hbase
    simpa [final, stored, storeRowPartial, loaded, shiftRowLoaded,
      show j ≠ 0 by omega, show j ≠ 1 by omega] using hf j hj hbase
  · simp [final]
  · intro j hj
    simp [final, stored, storeRowPartial, hj, hi, loaded, shiftRowLoaded]

/-- The shift primitive composes with caller control while certifying the full
eight-field row, including every unchanged moment/normalizer/weight word. -/
theorem shiftRow_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (row : SignScoreRow) (c : ℂ) (sigma : ℝ)
    (hpc : s.pc = before.length) (h1 : s.indices 2 = 1) (h6 : s.indices 6 = 6)
    (hcr : s.registers 8 = c.re) (hci : s.registers 9 = c.im) (hsigma : s.registers 10 = sigma)
    (hmem : ∀ j < 8, s.memory (s.indices 3 + j) = row.registers j) :
    ∃ s' : MachineState,
      execute (embedProgram before shiftRowProgram after stop) 21 s = some s' ∧
      (embedProgram before shiftRowProgram after stop)[s'.pc]? = some stop ∧
      (∀ j < 8, s'.memory (s.indices 3 + j) = (cacheShiftedRow row c sigma).registers j) ∧
      (∀ k, k < s.indices 3 ∨ s.indices 3 + 8 ≤ k → s'.memory k = s.memory k) ∧
      (∀ j, 2 ≤ j → j < 32 → s'.registers j = s.registers j) ∧
      s'.indices 3 = s.indices 3 + 8 ∧ (∀ j, j ≠ 3 → s'.indices j = s.indices j) := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨final, he, hh, hzr, hzi, hm, hf, hp, hi⟩ := shiftRowProgram_correct source row.z c sigma
    rfl h1 h6 (by simpa [source, SignScoreRow.registers, scalarSignScoreRegisters] using hmem 0 (by omega))
    (by simpa [source, SignScoreRow.registers, scalarSignScoreRegisters] using hmem 1 (by omega))
    hcr hci hsigma
  have hstart : relocateState before.length source = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, source]
  refine ⟨relocateState before.length final, ?_, ?_, ?_, ?_, hf, hp, hi⟩
  · simpa only [hstart] using embedProgram_execute before shiftRowProgram after stop 21 source final he
  · exact embedProgram_halt_target before shiftRowProgram after stop final hh
  · intro j hj
    change final.memory (s.indices 3 + j) = _
    by_cases hj0 : j = 0
    · subst j
      simpa [source, cacheShiftedRow, SignScoreRow.registers, scalarSignScoreRegisters] using hzr
    · by_cases hj1 : j = 1
      · subst j
        simpa [source, cacheShiftedRow, SignScoreRow.registers, scalarSignScoreRegisters] using hzi
      · have hfield : (cacheShiftedRow row c sigma).registers j = row.registers j := by
          interval_cases j <;> first | contradiction | rfl
        exact (hm _ (Or.inr (by change s.indices 3 + 2 ≤ s.indices 3 + j; omega))).trans
          ((hmem j hj).trans hfield.symm)
  · intro k hk
    exact hm k (by change k < s.indices 3 ∨ s.indices 3 + 2 ≤ k; omega)

theorem cacheShiftedRow_plus_to_minus (row : SignScoreRow) (c : ℂ) :
    cacheShiftedRow (cacheAdvancedRow row c 1) c (-2) = cacheAdvancedRow row c (-1) := by
  cases row
  simp [cacheShiftedRow, cacheAdvancedRow]
  ring

theorem cacheShiftedRow_minus_to_plus (row : SignScoreRow) (c : ℂ) :
    cacheShiftedRow (cacheAdvancedRow row c (-1)) c 2 = cacheAdvancedRow row c 1 := by
  cases row
  simp [cacheShiftedRow, cacheAdvancedRow]
  ring

/-! Uniform moment-preserving population shifts. -/

def populationShiftPrefix : Program := [
  .indexLiteral 1 0 1,
  .indexLiteral 2 1 2,
  .indexLiteral 4 8 3,
  .indexLiteral 6 6 4,
  .indexLiteral 3 0 5,
  .indexMul 5 0 4 6,
  .indexBranchLT 1 0 7 33,
  .read 8 5 8,
  .indexAdd 5 5 2 9,
  .read 9 5 10,
  .indexAdd 5 5 2 11]

/-- Cache words occupy [0,8m), followed by the current m complex coefficients.
Index0 supplies m and real register10 supplies the common shift multiplier. All code,
including the relocated row primitive, is fixed independently of m and data. -/
def populationShiftProgram : Program :=
  embedProgram populationShiftPrefix shiftRowProgram [.halt] (.indexAdd 1 1 2 6)

theorem populationShiftProgram_length : populationShiftProgram.length = 34 := by
  simp [populationShiftProgram, embedProgram, populationShiftPrefix, shiftRowProgram_length]

theorem populationShiftProgram_prefix (j : ℕ) (hj : j < 11) :
    populationShiftProgram[j]? = populationShiftPrefix[j]? := by
  unfold populationShiftProgram embedProgram
  rw [List.append_assoc]
  exact List.getElem?_append_left (by simpa only [populationShiftPrefix, List.length_cons,
    List.length_nil] using hj)

theorem populationShiftProgram_halt : populationShiftProgram[33]? = some .halt := by
  have hlen : (populationShiftPrefix ++
      shiftRowProgram.map (relocateInstruction populationShiftPrefix.length (.indexAdd 1 1 2 6))).length = 33 := by
    simp [populationShiftPrefix, shiftRowProgram_length]
  simpa only [populationShiftProgram, embedProgram, ← hlen] using instruction_at_prefix
    (populationShiftPrefix ++
      shiftRowProgram.map (relocateInstruction populationShiftPrefix.length (.indexAdd 1 1 2 6))) [] .halt

noncomputable def populationShiftCoeffReady (s : MachineState) (c : ℂ) : MachineState :=
  {s with
    pc := 11
    registers := Function.update (Function.update s.registers 8 c.re) 9 c.im
    indices := Function.update s.indices 5 (s.indices 5 + 2)}

theorem populationShiftProgram_coefficients (s : MachineState) (c : ℂ)
    (hpc : s.pc = 7) (h1 : s.indices 2 = 1)
    (hcr : s.memory (s.indices 5) = c.re) (hci : s.memory (s.indices 5 + 1) = c.im) :
    execute populationShiftProgram 4 s = some (populationShiftCoeffReady s c) := by
  simp [execute, step, populationShiftProgram_prefix, populationShiftPrefix, hpc, h1,
    hcr, hci, populationShiftCoeffReady, Nat.add_assoc]

/-- A population-loop body really fetches its coefficient, advances its
coefficient pointer, and uses the 21-transition moment-preserving stored shift. Its
replacement halt is the caller's index increment, not an unproved subroutine. -/
theorem populationShiftProgram_body (s : MachineState) (row : SignScoreRow)
    (c : ℂ) (sigma : ℝ) (hpc : s.pc = 7) (h1 : s.indices 2 = 1)
    (h6 : s.indices 6 = 6) (hsigma : s.registers 10 = sigma)
    (hcr : s.memory (s.indices 5) = c.re) (hci : s.memory (s.indices 5 + 1) = c.im)
    (hmem : ∀ j < 8, s.memory (s.indices 3 + j) = row.registers j) :
    ∃ s' : MachineState,
      execute populationShiftProgram 25 s = some s' ∧
      populationShiftProgram[s'.pc]? = some (.indexAdd 1 1 2 6) ∧
      (∀ j < 8, s'.memory (s.indices 3 + j) = (cacheShiftedRow row c sigma).registers j) ∧
      (∀ k, k < s.indices 3 ∨ s.indices 3 + 8 ≤ k → s'.memory k = s.memory k) ∧
      (∀ j, 10 ≤ j → j < 32 → s'.registers j = s.registers j) ∧
      s'.indices 3 = s.indices 3 + 8 ∧ s'.indices 5 = s.indices 5 + 2 ∧
      (∀ j, j ≠ 3 → j ≠ 5 → s'.indices j = s.indices j) := by
  let ready := populationShiftCoeffReady s c
  have heCoeff := populationShiftProgram_coefficients s c hpc h1 hcr hci
  obtain ⟨final, heRow, hstop, hr, hm, hf, hp, hi⟩ :=
    shiftRow_in_caller populationShiftPrefix [.halt] (.indexAdd 1 1 2 6) ready row c sigma
      rfl (by simpa [ready, populationShiftCoeffReady] using h1)
      (by simpa [ready, populationShiftCoeffReady] using h6)
      (by simp [ready, populationShiftCoeffReady]) (by simp [ready, populationShiftCoeffReady])
      (by simpa [ready, populationShiftCoeffReady] using hsigma) (by
        simpa [ready, populationShiftCoeffReady] using hmem)
  have heRow' : execute populationShiftProgram 21 (populationShiftCoeffReady s c) = some final := heRow
  refine ⟨final, ?_, hstop, hr, hm, ?_, hp, ?_, ?_⟩
  · rw [show 25 = 4 + 21 by rfl, execute_add, heCoeff, Option.bind_some]
    exact heRow'
  · intro j hj hbound
    have h := hf j (by omega) hbound
    simpa [ready, populationShiftCoeffReady, show j ≠ 8 by omega, show j ≠ 9 by omega] using h
  · simpa [ready, populationShiftCoeffReady] using hi 5 (by omega)
  · intro j hj3 hj5
    simpa [ready, populationShiftCoeffReady, hj5] using hi j hj3

noncomputable def populationShiftInvariant (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℂ) (sigma : ℝ) (memory : ℕ → ℝ) (j : ℕ) (s : MachineState) : Prop :=
  s.indices 3 = 8 * j ∧ s.indices 5 = 8 * m + 2 * j ∧ s.indices 4 = 8 ∧ s.indices 6 = 6 ∧
    s.registers 10 = sigma ∧
    (∀ i < m, ∀ r < 8, s.memory (8 * i + r) =
      if i < j then (cacheShiftedRow (rows i) (coeffs i) sigma).registers r else (rows i).registers r) ∧
    (∀ k, 8 * m ≤ k → s.memory k = memory k)

theorem populationShiftProgram_loop (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℂ) (sigma : ℝ) (memory : ℕ → ℝ)
    (hcoeffs : ∀ i < m, memory (8 * m + 2 * i) = (coeffs i).re ∧
      memory (8 * m + 2 * i + 1) = (coeffs i).im)
    (s : MachineState) (hpc : s.pc = 6) (hm : s.indices 0 = m)
    (hzero : s.indices 1 = 0) (h1 : s.indices 2 = 1)
    (hInv : populationShiftInvariant m rows coeffs sigma memory 0 s) :
    ∃ (t : ℕ) (s' : MachineState),
      execute populationShiftProgram t s = some s' ∧ Halted populationShiftProgram s' ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) =
        (cacheShiftedRow (rows i) (coeffs i) sigma).registers r) ∧
      (∀ k, 8 * m ≤ k → s'.memory k = memory k) ∧ t ≤ 27 * m + 1 := by
  have hguard : populationShiftProgram[6]? = some (.indexBranchLT 1 0 7 33) := by
    rw [populationShiftProgram_prefix _ (by omega)]
    rfl
  have hbody : ∀ (j : ℕ) (a : MachineState), j < m → a.pc = 6 →
      a.indices 1 = j → a.indices 0 = m → a.indices 2 = 1 →
      populationShiftInvariant m rows coeffs sigma memory j a →
      ∃ (t : ℕ) (b : MachineState),
        execute populationShiftProgram t {a with pc := 7} = some b ∧ t ≤ 25 ∧
        populationShiftProgram[b.pc]? = some (.indexAdd 1 1 2 6) ∧
        b.indices 1 = j ∧ b.indices 0 = m ∧ b.indices 2 = 1 ∧
        populationShiftInvariant m rows coeffs sigma memory (j + 1) (countedLoopBump b 1 2 6) := by
    intro j a hj hp hc hl ho hi
    rcases hi with ⟨hPointer, hCoeffPointer, hEight, hSix, hSigma, hRows, hOutside⟩
    have hcr : a.memory (a.indices 5) = (coeffs j).re := by
      rw [hCoeffPointer, hOutside _ (by omega)]
      exact (hcoeffs j hj).1
    have hci : a.memory (a.indices 5 + 1) = (coeffs j).im := by
      rw [hCoeffPointer, hOutside _ (by omega)]
      exact (hcoeffs j hj).2
    have hrow : ∀ r < 8, ({a with pc := 7} : MachineState).memory
        (({a with pc := 7} : MachineState).indices 3 + r) = (rows j).registers r := by
      intro r hr
      change a.memory (a.indices 3 + r) = _
      rw [hPointer]
      simpa only [lt_self_iff_false, ite_false] using hRows j hj r hr
    obtain ⟨b, he, hstop, hStored, hUnchanged, hRegisters, hPointerB, hCoeffB, hIndices⟩ :=
      populationShiftProgram_body {a with pc := 7} (rows j) (coeffs j) sigma rfl ho
        hSix hSigma hcr hci hrow
    refine ⟨25, b, he, le_rfl, hstop, ?_, ?_, ?_, ?_⟩
    · exact (hIndices 1 (by omega) (by omega)).trans hc
    · exact (hIndices 0 (by omega) (by omega)).trans hl
    · exact (hIndices 2 (by omega) (by omega)).trans ho
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change Function.update b.indices 1 (b.indices 1 + b.indices 2) 3 = _
        simp only [Function.update_of_ne (by omega : (3 : ℕ) ≠ 1)]
        rw [hPointerB, hPointer]
        omega
      · change Function.update b.indices 1 (b.indices 1 + b.indices 2) 5 = _
        simp only [Function.update_of_ne (by omega : (5 : ℕ) ≠ 1)]
        rw [hCoeffB, hCoeffPointer]
        omega
      · change Function.update b.indices 1 (b.indices 1 + b.indices 2) 4 = _
        simp only [Function.update_of_ne (by omega : (4 : ℕ) ≠ 1)]
        exact (hIndices 4 (by omega) (by omega)).trans hEight
      · change Function.update b.indices 1 (b.indices 1 + b.indices 2) 6 = _
        simp only [Function.update_of_ne (by omega : (6 : ℕ) ≠ 1)]
        exact (hIndices 6 (by omega) (by omega)).trans hSix
      · exact (hRegisters 10 le_rfl (by omega)).trans hSigma
      · intro i hi r hr
        change b.memory (8 * i + r) = _
        by_cases hij : i = j
        · subst i
          simpa [hPointer] using hStored r hr
        · have hout : 8 * i + r < a.indices 3 ∨ a.indices 3 + 8 ≤ 8 * i + r := by
            rw [hPointer]
            omega
          rw [hUnchanged _ hout]
          have hcompare : (i < j + 1) ↔ (i < j) := by omega
          simpa only [hcompare] using hRows i hi r hr
      · intro k hk
        change b.memory k = _
        have hout : a.indices 3 + 8 ≤ k := by rw [hPointer]; omega
        exact (hUnchanged k (Or.inr hout)).trans (hOutside k hk)
  obtain ⟨t, s', he, hp, hc, hl, ho, hi, ht⟩ := countedLoop_execution_at
    populationShiftProgram 1 0 2 6 7 33 m 25 (by omega) (by omega) hguard
    (populationShiftInvariant m rows coeffs sigma memory) hbody m 0 s (by omega)
    hpc hzero hm h1 hInv
  rcases hi with ⟨hPointer, hCoeffPointer, hEight, hSix, hSigma, hRows, hOutside⟩
  refine ⟨t, s', he, ?_, ?_, hOutside, by omega⟩
  · simpa only [Halted, hp] using populationShiftProgram_halt
  · intro i hi r hr
    simpa only [hi, ite_true] using hRows i hi r hr

noncomputable def populationShiftReady (s : MachineState) (m : ℕ) : MachineState :=
  {s with
    pc := 6
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.indices 1 0) 2 1) 4 8) 6 6) 3 0) 5 (8 * m)}


theorem populationShiftProgram_setup (s : MachineState) (m : ℕ)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) :
    execute populationShiftProgram 6 s = some (populationShiftReady s m) := by
  simp [execute, step, populationShiftProgram_prefix, populationShiftPrefix, hpc, hm,
    populationShiftReady, Nat.mul_comm]

/-- One uniform program shifts all m cached partial sums for a supplied multiplier,
without changing moments, including every coefficient/setup/loop/address instruction. It
preserves the coefficient table and every cell beyond the cache. No sign choice
or outer coordinate loop is asserted by this one-population update theorem. -/
theorem populationShiftProgram_correct (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℂ) (sigma : ℝ) (s : MachineState)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hsigma : s.registers 10 = sigma)
    (hrows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r)
    (hcoeffs : ∀ i < m, s.memory (8 * m + 2 * i) = (coeffs i).re ∧
      s.memory (8 * m + 2 * i + 1) = (coeffs i).im) :
    ∃ (t : ℕ) (s' : MachineState),
      execute populationShiftProgram t s = some s' ∧ Halted populationShiftProgram s' ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) =
        (cacheShiftedRow (rows i) (coeffs i) sigma).registers r) ∧
      (∀ k, 8 * m ≤ k → s'.memory k = s.memory k) ∧ t ≤ 27 * m + 7 := by
  have hInv : populationShiftInvariant m rows coeffs sigma s.memory 0 (populationShiftReady s m) := by
    refine ⟨by simp [populationShiftReady], by simp [populationShiftReady],
      by simp [populationShiftReady], by simp [populationShiftReady], hsigma, ?_, fun _ _ => rfl⟩
    intro i hi r hr
    simpa only [populationShiftReady, Nat.not_lt_zero, ite_false] using hrows i hi r hr
  obtain ⟨t, s', he, hh, hr, hout, ht⟩ := populationShiftProgram_loop m rows coeffs sigma s.memory hcoeffs
    (populationShiftReady s m) rfl (by simpa [populationShiftReady] using hm)
    (by simp [populationShiftReady]) (by simp [populationShiftReady]) hInv
  refine ⟨6 + t, s', ?_, hh, hr, hout, by omega⟩
  rw [execute_add, populationShiftProgram_setup s m hpc hm, Option.bind_some]
  exact he

/-! Kernel-checked instruction frames and reusable caller interfaces. -/

def Instruction.indexDestination : Instruction → Option ℕ
  | .indexLiteral dst _ _ => some dst
  | .indexAdd dst _ _ _ => some dst
  | .indexSub dst _ _ _ => some dst
  | .indexMul dst _ _ _ => some dst
  | _ => none

/-- A decidable syntactic frame condition. Its concrete certificates reduce
only finite instruction syntax, never executions on real input data. -/
def programKeepsIndex (p : Program) (r : ℕ) : Prop :=
  p.all (fun instruction => decide (instruction.indexDestination ≠ some r)) = true

theorem step_keeps_index (p : Program) (r : ℕ) (s s' : MachineState)
    (hKeep : programKeepsIndex p r) (he : step p s = some s') :
    s'.indices r = s.indices r := by
  cases hat : p[s.pc]? with
  | none => simp [step, hat] at he
  | some instruction =>
    have hNo : instruction.indexDestination ≠ some r :=
      of_decide_eq_true ((List.all_eq_true.mp hKeep) instruction (List.mem_of_getElem? hat))
    cases instruction <;> simp [step, hat] at he
    all_goals try split_ifs at he
    all_goals try rcases he with ⟨hzero, he⟩
    all_goals try subst s'
    all_goals simp_all [Instruction.indexDestination, Function.update_apply]
    all_goals intro h; exact False.elim (hNo h.symm)

theorem execute_keeps_index (p : Program) (r t : ℕ) (s s' : MachineState)
    (hKeep : programKeepsIndex p r) (he : execute p t s = some s') :
    s'.indices r = s.indices r := by
  induction t generalizing s with
  | zero =>
    simp only [execute, Option.some.injEq] at he
    subst s'
    rfl
  | succ t ih =>
    cases hstep : step p s with
    | none => simp [execute, hstep] at he
    | some mid =>
      have htail : execute p t mid = some s' := by
        simpa only [execute, hstep, Option.bind_some] using he
      exact (ih mid htail).trans (step_keeps_index p r s mid hKeep hstep)

def programIndexWritesBelow (p : Program) (bound : ℕ) : Prop :=
  p.all (fun instruction => match instruction.indexDestination with
    | none => true
    | some r => decide (r < bound)) = true

theorem programIndexWritesBelow_keeps (p : Program) (bound r : ℕ)
    (hWrites : programIndexWritesBelow p bound) (hr : bound ≤ r) :
    programKeepsIndex p r := by
  apply List.all_eq_true.mpr
  intro instruction hi
  have hSmall := (List.all_eq_true.mp hWrites) instruction hi
  apply decide_eq_true
  cases hat : instruction.indexDestination with
  | none => simp [hat]
  | some k =>
    have hk : k < bound := by simpa only [hat, decide_eq_true_eq] using hSmall
    simp only [hat, ne_eq, Option.some.injEq]
    omega

theorem execute_keeps_large_indices (p : Program) (bound t : ℕ) (s s' : MachineState)
    (hWrites : programIndexWritesBelow p bound) (he : execute p t s = some s') :
    ∀ r, bound ≤ r → s'.indices r = s.indices r := by
  intro r hr
  exact execute_keeps_index p r t s s' (programIndexWritesBelow_keeps p bound r hWrites hr) he

theorem scoreSumProgram_keeps_dimension : programKeepsIndex scoreSumProgram 0 := by
  unfold programKeepsIndex
  decide

theorem populationCacheProgram_keeps_dimension : programKeepsIndex populationCacheProgram 0 := by
  unfold programKeepsIndex
  decide

theorem scoreSumProgram_index_writes : programIndexWritesBelow scoreSumProgram 7 := by
  unfold programIndexWritesBelow
  decide

theorem populationCacheProgram_index_writes : programIndexWritesBelow populationCacheProgram 7 := by
  unfold programIndexWritesBelow
  decide

theorem populationShiftProgram_keeps_dimension : programKeepsIndex populationShiftProgram 0 := by
  unfold programKeepsIndex
  decide

theorem populationShiftProgram_index_writes : programIndexWritesBelow populationShiftProgram 7 := by
  unfold programIndexWritesBelow
  decide

noncomputable def scoreSumReadyFrom (s : MachineState) : MachineState :=
  {s with
    pc := 4
    registers := Function.update s.registers 10 0
    indices := Function.update (Function.update (Function.update s.indices 1 0) 2 1) 3 0}

/-- General setup accepts arbitrary unused index registers. No caller must zero
its outer-loop metadata before using the score subroutine. -/
theorem scoreSumProgram_setup_from (s : MachineState) (hpc : s.pc = 0) :
    execute scoreSumProgram 4 s = some (scoreSumReadyFrom s) := by
  simp [execute, step, scoreSumProgram_prefix, scoreSumPrefix, hpc, scoreSumReadyFrom]

theorem scoreSumProgram_correct_from (m : ℕ) (rows : ℕ → SignScoreRow) (s : MachineState)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hN : ∀ i < m, (rows i).N ≠ 0)
    (hmem : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r) :
    ∃ (t : ℕ) (s' : MachineState),
      execute scoreSumProgram t s = some s' ∧ Halted scoreSumProgram s' ∧
      s'.registers 10 = ∑ i ∈ Finset.range m, (rows i).score ∧ s'.memory = s.memory ∧
      s'.indices 0 = m ∧ (∀ r, 7 ≤ r → s'.indices r = s.indices r) ∧ t ≤ 104 * m + 5 := by
  have hInv : scoreSumInvariant rows s.memory 0 (scoreSumReadyFrom s) := by
    simp [scoreSumInvariant, scoreSumReadyFrom]
  obtain ⟨t, s', he, hh, hs, hMemory, ht⟩ := scoreSumProgram_loop m rows s.memory hN hmem
    (scoreSumReadyFrom s) rfl (by simpa [scoreSumReadyFrom] using hm)
    (by simp [scoreSumReadyFrom]) (by simp [scoreSumReadyFrom]) hInv
  have hExec : execute scoreSumProgram (4 + t) s = some s' := by
    rw [execute_add, scoreSumProgram_setup_from s hpc, Option.bind_some]
    exact he
  refine ⟨4 + t, s', hExec, hh, hs, hMemory, ?_, ?_, by omega⟩
  · exact (execute_keeps_index scoreSumProgram 0 (4 + t) s s' scoreSumProgram_keeps_dimension hExec).trans hm
  · exact execute_keeps_large_indices scoreSumProgram 7 (4 + t) s s' scoreSumProgram_index_writes hExec

theorem scoreSum_in_caller (before after : Program) (stop : Instruction)
    (m : ℕ) (rows : ℕ → SignScoreRow) (s : MachineState)
    (hpc : s.pc = before.length) (hm : s.indices 0 = m) (hN : ∀ i < m, (rows i).N ≠ 0)
    (hmem : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (embedProgram before scoreSumProgram after stop) t s = some s' ∧
      (embedProgram before scoreSumProgram after stop)[s'.pc]? = some stop ∧
      s'.registers 10 = ∑ i ∈ Finset.range m, (rows i).score ∧ s'.memory = s.memory ∧
      s'.indices 0 = m ∧ (∀ r, 7 ≤ r → s'.indices r = s.indices r) ∧ t ≤ 104 * m + 5 := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hs, hMemory, hDimension, hMetadata, ht⟩ :=
    scoreSumProgram_correct_from m rows source rfl hm hN hmem
  have hstart : relocateState before.length source = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, source]
  refine ⟨t, relocateState before.length final, ?_, ?_, hs, hMemory, hDimension, hMetadata, ht⟩
  · simpa only [hstart] using embedProgram_execute before scoreSumProgram after stop t source final he
  · exact embedProgram_halt_target before scoreSumProgram after stop final hh

theorem populationCache_in_caller (before after : Program) (stop : Instruction)
    (m : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℂ) (sigma : ℝ) (s : MachineState)
    (hpc : s.pc = before.length) (hm : s.indices 0 = m) (hsigma : s.registers 10 = sigma)
    (hrows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r)
    (hcoeffs : ∀ i < m, s.memory (8 * m + 2 * i) = (coeffs i).re ∧
      s.memory (8 * m + 2 * i + 1) = (coeffs i).im) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (embedProgram before populationCacheProgram after stop) t s = some s' ∧
      (embedProgram before populationCacheProgram after stop)[s'.pc]? = some stop ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) =
        (cacheAdvancedRow (rows i) (coeffs i) sigma).registers r) ∧
      (∀ k, 8 * m ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ (∀ r, 7 ≤ r → s'.indices r = s.indices r) ∧ t ≤ 97 * m + 6 := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hr, hMemory, ht⟩ :=
    populationCacheProgram_correct m rows coeffs sigma source rfl hm hsigma hrows hcoeffs
  have hDimension := execute_keeps_index populationCacheProgram 0 t source final populationCacheProgram_keeps_dimension he
  have hMetadata := execute_keeps_large_indices populationCacheProgram 7 t source final populationCacheProgram_index_writes he
  have hstart : relocateState before.length source = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, source]
  refine ⟨t, relocateState before.length final, ?_, ?_, hr, hMemory, hDimension.trans hm, hMetadata, ht⟩
  · simpa only [hstart] using embedProgram_execute before populationCacheProgram after stop t source final he
  · exact embedProgram_halt_target before populationCacheProgram after stop final hh

theorem populationShift_in_caller (before after : Program) (stop : Instruction)
    (m : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℂ) (sigma : ℝ) (s : MachineState)
    (hpc : s.pc = before.length) (hm : s.indices 0 = m) (hsigma : s.registers 10 = sigma)
    (hrows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r)
    (hcoeffs : ∀ i < m, s.memory (8 * m + 2 * i) = (coeffs i).re ∧
      s.memory (8 * m + 2 * i + 1) = (coeffs i).im) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (embedProgram before populationShiftProgram after stop) t s = some s' ∧
      (embedProgram before populationShiftProgram after stop)[s'.pc]? = some stop ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) =
        (cacheShiftedRow (rows i) (coeffs i) sigma).registers r) ∧
      (∀ k, 8 * m ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ (∀ r, 7 ≤ r → s'.indices r = s.indices r) ∧ t ≤ 27 * m + 7 := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hr, hMemory, ht⟩ :=
    populationShiftProgram_correct m rows coeffs sigma source rfl hm hsigma hrows hcoeffs
  have hDimension := execute_keeps_index populationShiftProgram 0 t source final populationShiftProgram_keeps_dimension he
  have hMetadata := execute_keeps_large_indices populationShiftProgram 7 t source final populationShiftProgram_index_writes he
  have hstart : relocateState before.length source = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, source]
  refine ⟨t, relocateState before.length final, ?_, ?_, hr, hMemory, hDimension.trans hm, hMetadata, ht⟩
  · simpa only [hstart] using embedProgram_execute before populationShiftProgram after stop t source final he
  · exact embedProgram_halt_target before populationShiftProgram after stop final hh

/-! Complete greedy coordinate decision with protected scores and sign output. -/

open scoped BigOperators

/-- An ordinary equal-target branch, charged as one instruction. -/
def coordinateJump (target : ℕ) : Instruction := .branchEQ 0 0 target target

def coordinatePrefix : Program := [
  .indexLiteral 6 10 1,
  .indexMul 7 0 6 2,
  .indexLiteral 6 1 3,
  .indexAdd 8 7 6 4,
  .indexAdd 9 8 6 5,
  .literal 10 1 6]

def coordinateAdvanceCode : Program :=
  populationCacheProgram.map (relocateInstruction 6 (coordinateJump 109))

def coordinatePlusScoreCode : Program :=
  scoreSumProgram.map (relocateInstruction 109 (.write 7 10 218))

def coordinateMinusLiteral : Program := [.literal 10 (-2) 219]

def coordinateMinusShiftCode : Program :=
  populationShiftProgram.map (relocateInstruction 219 (coordinateJump 253))

def coordinateMinusScoreCode : Program :=
  scoreSumProgram.map (relocateInstruction 253 (.write 8 10 362))

def coordinateComparisonCode : Program := [
  .read 0 7 363,
  .read 1 8 364,
  .branchLT 0 1 402 365,
  .literal 10 2 366]

def coordinateRestoreCode : Program :=
  populationShiftProgram.map (relocateInstruction 366 (.literal 10 1 400))

def coordinateExitCode : Program := [
  .write 9 10 401,
  .halt,
  .literal 10 (-1) 403,
  .write 9 10 401]

def coordinateBeforePlusScore : Program := coordinatePrefix ++ coordinateAdvanceCode

def coordinateBeforeMinusShift : Program :=
  coordinateBeforePlusScore ++ coordinatePlusScoreCode ++ coordinateMinusLiteral

def coordinateBeforeMinusScore : Program := coordinateBeforeMinusShift ++ coordinateMinusShiftCode

def coordinateBeforeRestore : Program :=
  coordinateBeforeMinusScore ++ coordinateMinusScoreCode ++ coordinateComparisonCode

def coordinateAfterMinusScore : Program := coordinateComparisonCode ++ coordinateRestoreCode ++ coordinateExitCode

def coordinateAfterMinusShift : Program := coordinateMinusScoreCode ++ coordinateAfterMinusScore

def coordinateAfterPlusScore : Program := coordinateMinusLiteral ++ coordinateMinusShiftCode ++ coordinateAfterMinusShift

def coordinateAfterAdvance : Program := coordinatePlusScoreCode ++ coordinateAfterPlusScore

/-- A single greedy coordinate decision. Workspace 10m,10m+1 stores the two
scores, and 10m+2 stores ±1. Current coefficients are the m complex pairs after
the 8m-word cache. A plus tie restores the plus candidate; minus skips restore.
Only rational literals and the previously specified machine instructions occur. -/
def greedyCoordinateProgram : Program := coordinateBeforeRestore ++ coordinateRestoreCode ++ coordinateExitCode

theorem coordinate_context_lengths :
    coordinatePrefix.length = 6 ∧ coordinateBeforePlusScore.length = 109 ∧
    coordinateBeforeMinusShift.length = 219 ∧ coordinateBeforeMinusScore.length = 253 ∧
    coordinateBeforeRestore.length = 366 ∧ greedyCoordinateProgram.length = 404 := by
  simp [coordinatePrefix, coordinateBeforePlusScore, coordinateBeforeMinusShift,
    coordinateBeforeMinusScore, coordinateBeforeRestore, greedyCoordinateProgram,
    coordinateAdvanceCode, coordinatePlusScoreCode, coordinateMinusLiteral,
    coordinateMinusShiftCode, coordinateMinusScoreCode, coordinateComparisonCode,
    coordinateRestoreCode, coordinateExitCode, populationCacheProgram_length,
    populationShiftProgram_length, scoreSumProgram_length]

theorem greedyCoordinateProgram_advance :
    greedyCoordinateProgram = embedProgram coordinatePrefix populationCacheProgram
      coordinateAfterAdvance (coordinateJump 109) := by
  simp only [greedyCoordinateProgram, coordinateBeforeRestore, coordinateBeforeMinusScore,
    coordinateBeforeMinusShift, coordinateBeforePlusScore, coordinateAfterAdvance,
    coordinateAfterPlusScore, coordinateAfterMinusShift, coordinateAfterMinusScore,
    embedProgram, coordinateAdvanceCode, coordinate_context_lengths.1, List.append_assoc]

theorem greedyCoordinateProgram_plus_score :
    greedyCoordinateProgram = embedProgram coordinateBeforePlusScore scoreSumProgram
      coordinateAfterPlusScore (.write 7 10 218) := by
  simp only [greedyCoordinateProgram, coordinateBeforeRestore, coordinateBeforeMinusScore,
    coordinateBeforeMinusShift, coordinateAfterPlusScore, coordinateAfterMinusShift,
    coordinateAfterMinusScore, embedProgram, coordinatePlusScoreCode,
    coordinate_context_lengths.2.1, List.append_assoc]

theorem greedyCoordinateProgram_minus_shift :
    greedyCoordinateProgram = embedProgram coordinateBeforeMinusShift populationShiftProgram
      coordinateAfterMinusShift (coordinateJump 253) := by
  simp only [greedyCoordinateProgram, coordinateBeforeRestore, coordinateBeforeMinusScore,
    coordinateAfterMinusShift, coordinateAfterMinusScore, embedProgram, coordinateMinusShiftCode,
    coordinate_context_lengths.2.2.1, List.append_assoc]

theorem greedyCoordinateProgram_minus_score :
    greedyCoordinateProgram = embedProgram coordinateBeforeMinusScore scoreSumProgram
      coordinateAfterMinusScore (.write 8 10 362) := by
  simp only [greedyCoordinateProgram, coordinateBeforeRestore, coordinateAfterMinusScore,
    embedProgram, coordinateMinusScoreCode, coordinate_context_lengths.2.2.2.1,
    List.append_assoc]

theorem greedyCoordinateProgram_restore :
    greedyCoordinateProgram = embedProgram coordinateBeforeRestore populationShiftProgram
      coordinateExitCode (.literal 10 1 400) := by
  simp only [greedyCoordinateProgram, embedProgram, coordinateRestoreCode,
    coordinate_context_lengths.2.2.2.2.1]

theorem coordinateJump_execution (p : Program) (s : MachineState) (target : ℕ)
    (hat : p[s.pc]? = some (coordinateJump target)) :
    execute p 1 s = some {s with pc := target} := by
  simp [execute, step, hat, coordinateJump]

theorem coordinateExecute_trans (p : Program) (t u : ℕ) (s mid final : MachineState)
    (hfirst : execute p t s = some mid) (hsecond : execute p u mid = some final) :
    execute p (t + u) s = some final := by
  rw [execute_add, hfirst, Option.bind_some]
  exact hsecond

theorem coordinateLiteral_execution (p : Program) (s : MachineState) (dst target : ℕ) (q : ℚ)
    (hat : p[s.pc]? = some (.literal dst q target)) :
    execute p 1 s = some {s with pc := target, registers := Function.update s.registers dst (q : ℝ)} := by
  simp [execute, step, hat]

theorem coordinateRead_execution (p : Program) (s : MachineState) (dst address target : ℕ)
    (hat : p[s.pc]? = some (.read dst address target)) :
    execute p 1 s = some {s with
      pc := target
      registers := Function.update s.registers dst (s.memory (s.indices address))} := by
  simp [execute, step, hat]

theorem coordinateWrite_execution (p : Program) (s : MachineState) (address src target : ℕ)
    (hat : p[s.pc]? = some (.write address src target)) :
    execute p 1 s = some {s with
      pc := target
      memory := Function.update s.memory (s.indices address) (s.registers src)} := by
  simp [execute, step, hat]

theorem coordinateSegment_lookup (p before segment after : Program)
    (hp : p = before ++ segment ++ after) (j : ℕ) (hj : j < segment.length) :
    p[before.length + j]? = segment[j]? := by
  rw [hp, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact List.getElem?_append_left hj

theorem greedyCoordinateProgram_prefix (j : ℕ) (hj : j < 6) :
    greedyCoordinateProgram[j]? = coordinatePrefix[j]? := by
  rw [greedyCoordinateProgram_advance]
  unfold embedProgram
  rw [List.append_assoc]
  exact List.getElem?_append_left (by simpa only [coordinate_context_lengths.1] using hj)

theorem greedyCoordinateProgram_minus_literal :
    greedyCoordinateProgram[218]? = some (.literal 10 (-2) 219) := by
  have hlen : (coordinateBeforePlusScore ++ coordinatePlusScoreCode).length = 218 := by
    simp [coordinate_context_lengths.2.1, coordinatePlusScoreCode, scoreSumProgram_length]
  have hp : greedyCoordinateProgram =
      (coordinateBeforePlusScore ++ coordinatePlusScoreCode) ++ coordinateMinusLiteral ++
        (coordinateMinusShiftCode ++ coordinateAfterMinusShift) := by
    simp only [greedyCoordinateProgram, coordinateBeforeRestore, coordinateBeforeMinusScore,
      coordinateBeforeMinusShift, coordinateAfterMinusShift, coordinateAfterMinusScore, List.append_assoc]
  simpa only [hlen, Nat.add_zero, coordinateMinusLiteral, List.getElem?_cons_zero] using
    coordinateSegment_lookup greedyCoordinateProgram _ _ _ hp 0 (by simp [coordinateMinusLiteral])

theorem greedyCoordinateProgram_comparison (j : ℕ) (hj : j < 4) :
    greedyCoordinateProgram[362 + j]? = coordinateComparisonCode[j]? := by
  have hlen : (coordinateBeforeMinusScore ++ coordinateMinusScoreCode).length = 362 := by
    simp [coordinate_context_lengths.2.2.2.1, coordinateMinusScoreCode, scoreSumProgram_length]
  have hp : greedyCoordinateProgram =
      (coordinateBeforeMinusScore ++ coordinateMinusScoreCode) ++ coordinateComparisonCode ++
        (coordinateRestoreCode ++ coordinateExitCode) := by
    simp only [greedyCoordinateProgram, coordinateBeforeRestore, List.append_assoc]
  simpa only [hlen] using coordinateSegment_lookup greedyCoordinateProgram _ _ _ hp j
    (by simpa [coordinateComparisonCode] using hj)

theorem greedyCoordinateProgram_exit (j : ℕ) (hj : j < 4) :
    greedyCoordinateProgram[400 + j]? = coordinateExitCode[j]? := by
  have hlen : (coordinateBeforeRestore ++ coordinateRestoreCode).length = 400 := by
    simp [coordinate_context_lengths.2.2.2.2.1, coordinateRestoreCode, populationShiftProgram_length]
  have hp : greedyCoordinateProgram =
      (coordinateBeforeRestore ++ coordinateRestoreCode) ++ coordinateExitCode ++ [] := by
    simp only [greedyCoordinateProgram, List.append_nil]
  simpa only [hlen] using coordinateSegment_lookup greedyCoordinateProgram _ _ _ hp j
    (by simpa [coordinateExitCode] using hj)

structure CoordinateLayout (m : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℂ)
    (memory : ℕ → ℝ) (s : MachineState) : Prop where
  dimension : s.indices 0 = m
  plusSlot : s.indices 7 = 10 * m
  minusSlot : s.indices 8 = 10 * m + 1
  signSlot : s.indices 9 = 10 * m + 2
  storedRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r
  coefficients : ∀ i < m, s.memory (8 * m + 2 * i) = (coeffs i).re ∧
    s.memory (8 * m + 2 * i + 1) = (coeffs i).im
  tail : ∀ k, 10 * m + 3 ≤ k → s.memory k = memory k

theorem CoordinateLayout.transfer {m : ℕ} {rows nextRows : ℕ → SignScoreRow} {coeffs : ℕ → ℂ}
    {memory : ℕ → ℝ} {s s' : MachineState} (h : CoordinateLayout m rows coeffs memory s)
    (hDimension : s'.indices 0 = m) (hMetadata : ∀ r, 7 ≤ r → s'.indices r = s.indices r)
    (hRows : ∀ i < m, ∀ r < 8, s'.memory (8 * i + r) = (nextRows i).registers r)
    (hOutside : ∀ k, 8 * m ≤ k → s'.memory k = s.memory k) :
    CoordinateLayout m nextRows coeffs memory s' := by
  refine ⟨hDimension, (hMetadata 7 le_rfl).trans h.plusSlot,
    (hMetadata 8 (by omega)).trans h.minusSlot, (hMetadata 9 (by omega)).trans h.signSlot,
    hRows, ?_, ?_⟩
  · intro i hi
    constructor
    · exact (hOutside _ (by omega)).trans (h.coefficients i hi).1
    · exact (hOutside _ (by omega)).trans (h.coefficients i hi).2
  · intro k hk
    exact (hOutside k (by omega)).trans (h.tail k hk)

theorem CoordinateLayout.same_memory {m : ℕ} {rows : ℕ → SignScoreRow} {coeffs : ℕ → ℂ}
    {memory : ℕ → ℝ} {s s' : MachineState} (h : CoordinateLayout m rows coeffs memory s)
    (hDimension : s'.indices 0 = m) (hMetadata : ∀ r, 7 ≤ r → s'.indices r = s.indices r)
    (hMemory : s'.memory = s.memory) : CoordinateLayout m rows coeffs memory s' := by
  apply h.transfer hDimension hMetadata
  · simpa only [hMemory] using h.storedRows
  · intro k hk
    exact congrFun hMemory k

theorem CoordinateLayout.change_pc {m : ℕ} {rows : ℕ → SignScoreRow} {coeffs : ℕ → ℂ}
    {memory : ℕ → ℝ} {s : MachineState} (h : CoordinateLayout m rows coeffs memory s) (target : ℕ) :
    CoordinateLayout m rows coeffs memory {s with pc := target} := by
  exact ⟨h.dimension, h.plusSlot, h.minusSlot, h.signSlot, h.storedRows, h.coefficients, h.tail⟩

theorem CoordinateLayout.literal {m : ℕ} {rows : ℕ → SignScoreRow} {coeffs : ℕ → ℂ}
    {memory : ℕ → ℝ} {s : MachineState} (h : CoordinateLayout m rows coeffs memory s)
    (target dst : ℕ) (q : ℚ) :
    CoordinateLayout m rows coeffs memory
      {s with pc := target, registers := Function.update s.registers dst (q : ℝ)} := by
  exact ⟨h.dimension, h.plusSlot, h.minusSlot, h.signSlot, h.storedRows, h.coefficients, h.tail⟩

theorem CoordinateLayout.write_workspace {m : ℕ} {rows : ℕ → SignScoreRow} {coeffs : ℕ → ℂ}
    {memory : ℕ → ℝ} {s : MachineState} (h : CoordinateLayout m rows coeffs memory s)
    (target offset : ℕ) (hoffset : offset < 3) (v : ℝ) :
    CoordinateLayout m rows coeffs memory
      {s with pc := target, memory := Function.update s.memory (10 * m + offset) v} := by
  refine ⟨h.dimension, h.plusSlot, h.minusSlot, h.signSlot, ?_, ?_, ?_⟩
  · intro i hi r hr
    simpa only [Function.update_of_ne (by omega : 8 * i + r ≠ 10 * m + offset)] using h.storedRows i hi r hr
  · intro i hi
    constructor
    · simpa only [Function.update_of_ne (by omega : 8 * m + 2 * i ≠ 10 * m + offset)] using (h.coefficients i hi).1
    · simpa only [Function.update_of_ne (by omega : 8 * m + 2 * i + 1 ≠ 10 * m + offset)] using (h.coefficients i hi).2
  · intro k hk
    simpa only [Function.update_of_ne (by omega : k ≠ 10 * m + offset)] using h.tail k hk

noncomputable def coordinateReady (s : MachineState) (m : ℕ) : MachineState :=
  {s with
    pc := 6
    registers := Function.update s.registers 10 1
    indices := Function.update (Function.update (Function.update (Function.update
      s.indices 6 1) 7 (10 * m)) 8 (10 * m + 1)) 9 (10 * m + 2)}

theorem greedyCoordinateProgram_setup (s : MachineState) (m : ℕ)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) :
    execute greedyCoordinateProgram 6 s = some (coordinateReady s m) := by
  simp [execute, step, greedyCoordinateProgram_prefix, coordinatePrefix, hpc, hm,
    coordinateReady, Nat.mul_comm]
  funext r
  simp [Function.update_apply, Nat.add_assoc]
  split_ifs <;> simp_all

theorem coordinateReady_layout (m : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℂ)
    (s : MachineState) (hm : s.indices 0 = m)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r)
    (hCoeffs : ∀ i < m, s.memory (8 * m + 2 * i) = (coeffs i).re ∧
      s.memory (8 * m + 2 * i + 1) = (coeffs i).im) :
    CoordinateLayout m rows coeffs s.memory (coordinateReady s m) := by
  refine ⟨by simpa [coordinateReady] using hm, by simp [coordinateReady],
    by simp [coordinateReady], by simp [coordinateReady], hRows, hCoeffs, fun _ _ => rfl⟩

noncomputable def coordinatePlusRows (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℂ) : ℕ → SignScoreRow :=
  fun i => cacheAdvancedRow (rows i) (coeffs i) 1

noncomputable def coordinateMinusRows (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℂ) : ℕ → SignScoreRow :=
  fun i => cacheAdvancedRow (rows i) (coeffs i) (-1)

noncomputable def coordinateScoreSum (m : ℕ) (rows : ℕ → SignScoreRow) : ℝ :=
  ∑ i ∈ Finset.range m, (rows i).score

noncomputable def coordinateChosenRows (m : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℂ) : ℕ → SignScoreRow :=
  if coordinateScoreSum m (coordinateMinusRows rows coeffs) ≤ coordinateScoreSum m (coordinatePlusRows rows coeffs)
  then coordinatePlusRows rows coeffs else coordinateMinusRows rows coeffs

noncomputable def coordinateChosenSign (m : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℂ) : ℝ :=
  if coordinateScoreSum m (coordinateMinusRows rows coeffs) ≤ coordinateScoreSum m (coordinatePlusRows rows coeffs)
  then 1 else -1

theorem coordinateScoreSum_average (m : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℂ) :
    coordinateScoreSum m (coordinatePlusRows rows coeffs) + coordinateScoreSum m (coordinateMinusRows rows coeffs) =
      2 * coordinateScoreSum m rows := by
  simp only [coordinateScoreSum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := signScore_average (rows i).z (coeffs i) (rows i).S (rows i).T (rows i).U (rows i).N
  simp only [coordinatePlusRows, coordinateMinusRows, SignScoreRow.score, cacheAdvancedRow]
  simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul, ← sub_eq_add_neg]
  linear_combination (rows i).weight * h

theorem coordinateChosenRows_nondecreasing (m : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℂ) :
    coordinateScoreSum m rows ≤ coordinateScoreSum m (coordinateChosenRows m rows coeffs) := by
  have havg := coordinateScoreSum_average m rows coeffs
  unfold coordinateChosenRows
  split <;> linarith

/-- Actual execution through the plus update, score evaluation and saved score.
The saved total survives later subroutines because it is outside the cache. -/
theorem greedyCoordinateProgram_plus_saved (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℂ) (s : MachineState) (hpc : s.pc = 0) (hm : s.indices 0 = m)
    (hN : ∀ i < m, (rows i).N ≠ 0)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r)
    (hCoeffs : ∀ i < m, s.memory (8 * m + 2 * i) = (coeffs i).re ∧
      s.memory (8 * m + 2 * i + 1) = (coeffs i).im) :
    ∃ (t : ℕ) (s' : MachineState),
      execute greedyCoordinateProgram t s = some s' ∧ s'.pc = 218 ∧
      CoordinateLayout m (coordinatePlusRows rows coeffs) coeffs s.memory s' ∧
      s'.memory (10 * m) = coordinateScoreSum m (coordinatePlusRows rows coeffs) ∧ t ≤ 201 * m + 19 := by
  let ready := coordinateReady s m
  have heSetup := greedyCoordinateProgram_setup s m hpc hm
  have hReady := coordinateReady_layout m rows coeffs s hm hRows hCoeffs
  obtain ⟨tu, updated, heU, hstopU, hrU, houtU, hdU, hmetaU, htU⟩ :=
    populationCache_in_caller coordinatePrefix coordinateAfterAdvance (coordinateJump 109)
      m rows coeffs 1 ready (by simp only [coordinate_context_lengths.1, ready, coordinateReady]) hReady.dimension
      (by simp [ready, coordinateReady]) hReady.storedRows hReady.coefficients
  have heUpdate : execute greedyCoordinateProgram tu ready = some updated := by
    rw [greedyCoordinateProgram_advance]
    exact heU
  have hatUpdate : greedyCoordinateProgram[updated.pc]? = some (coordinateJump 109) := by
    simpa only [← greedyCoordinateProgram_advance] using hstopU
  have hUpdated : CoordinateLayout m (coordinatePlusRows rows coeffs) coeffs s.memory updated :=
    hReady.transfer hdU hmetaU hrU houtU
  let afterAdvance : MachineState := {updated with pc := 109}
  have heJump : execute greedyCoordinateProgram 1 updated = some afterAdvance :=
    coordinateJump_execution greedyCoordinateProgram updated 109 hatUpdate
  have hAfterAdvance := hUpdated.change_pc 109
  have heBeforeScore : execute greedyCoordinateProgram (6 + tu + 1) s = some afterAdvance := by
    exact coordinateExecute_trans _ _ _ _ _ _
      (coordinateExecute_trans _ _ _ _ _ _ heSetup heUpdate) heJump
  have hNPlus : ∀ i < m, (coordinatePlusRows rows coeffs i).N ≠ 0 := hN
  obtain ⟨tp, scored, heP, hstopP, hscoreP, hMemoryP, hdP, hmetaP, htP⟩ :=
    scoreSum_in_caller coordinateBeforePlusScore coordinateAfterPlusScore (.write 7 10 218)
      m (coordinatePlusRows rows coeffs) afterAdvance
      (by rw [coordinate_context_lengths.2.1]) hAfterAdvance.dimension hNPlus hAfterAdvance.storedRows
  have heScore : execute greedyCoordinateProgram tp afterAdvance = some scored := by
    rw [greedyCoordinateProgram_plus_score]
    exact heP
  have hatScore : greedyCoordinateProgram[scored.pc]? = some (.write 7 10 218) := by
    simpa only [← greedyCoordinateProgram_plus_score] using hstopP
  have hScored : CoordinateLayout m (coordinatePlusRows rows coeffs) coeffs s.memory scored :=
    hAfterAdvance.same_memory hdP hmetaP hMemoryP
  have hScore : scored.registers 10 = coordinateScoreSum m (coordinatePlusRows rows coeffs) := hscoreP
  let saved : MachineState := {scored with
    pc := 218
    memory := Function.update scored.memory (10 * m) (coordinateScoreSum m (coordinatePlusRows rows coeffs))}
  have heSave : execute greedyCoordinateProgram 1 scored = some saved := by
    simpa only [saved, hScored.plusSlot, hScore] using
      coordinateWrite_execution greedyCoordinateProgram scored 7 10 218 hatScore
  have hSaved : CoordinateLayout m (coordinatePlusRows rows coeffs) coeffs s.memory saved := by
    simpa only [saved, Nat.add_zero] using hScored.write_workspace 218 0 (by omega)
      (coordinateScoreSum m (coordinatePlusRows rows coeffs))
  refine ⟨6 + tu + 1 + tp + 1, saved, ?_, rfl, hSaved, ?_, by omega⟩
  · exact coordinateExecute_trans _ _ _ _ _ _
      (coordinateExecute_trans _ _ _ _ _ _ heBeforeScore heScore) heSave
  · simp [saved]

/-- The common prefix computes both candidate scores in real-field code,
preserving the saved plus score across minus conversion and score evaluation. -/
theorem greedyCoordinateProgram_candidates_saved (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℂ) (s : MachineState) (hpc : s.pc = 0) (hm : s.indices 0 = m)
    (hN : ∀ i < m, (rows i).N ≠ 0)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r)
    (hCoeffs : ∀ i < m, s.memory (8 * m + 2 * i) = (coeffs i).re ∧
      s.memory (8 * m + 2 * i + 1) = (coeffs i).im) :
    ∃ (t : ℕ) (s' : MachineState),
      execute greedyCoordinateProgram t s = some s' ∧ s'.pc = 362 ∧
      CoordinateLayout m (coordinateMinusRows rows coeffs) coeffs s.memory s' ∧
      s'.memory (10 * m) = coordinateScoreSum m (coordinatePlusRows rows coeffs) ∧
      s'.memory (10 * m + 1) = coordinateScoreSum m (coordinateMinusRows rows coeffs) ∧ t ≤ 332 * m + 34 := by
  obtain ⟨tp, plusSaved, hePlus, hpPlus, hPlus, hSavedPlus, htPlus⟩ :=
    greedyCoordinateProgram_plus_saved m rows coeffs s hpc hm hN hRows hCoeffs
  let minusReady : MachineState := {plusSaved with
    pc := 219
    registers := Function.update plusSaved.registers 10 (-2)}
  have hatLiteral : greedyCoordinateProgram[plusSaved.pc]? = some (.literal 10 (-2) 219) := by
    simpa only [hpPlus] using greedyCoordinateProgram_minus_literal
  have heLiteral : execute greedyCoordinateProgram 1 plusSaved = some minusReady := by
    simpa [minusReady] using coordinateLiteral_execution greedyCoordinateProgram plusSaved 10 219 (-2) hatLiteral
  have hReady : CoordinateLayout m (coordinatePlusRows rows coeffs) coeffs s.memory minusReady := by
    simpa [minusReady] using hPlus.literal 219 10 (-2)
  obtain ⟨tm, shifted, heM, hstopM, hrM, houtM, hdM, hmetaM, htM⟩ :=
    populationShift_in_caller coordinateBeforeMinusShift coordinateAfterMinusShift (coordinateJump 253)
      m (coordinatePlusRows rows coeffs) coeffs (-2) minusReady
      (by simp only [coordinate_context_lengths.2.2.1, minusReady]) hReady.dimension
      (by simp [minusReady]) hReady.storedRows hReady.coefficients
  have heShift : execute greedyCoordinateProgram tm minusReady = some shifted := by
    rw [greedyCoordinateProgram_minus_shift]
    exact heM
  have hatShift : greedyCoordinateProgram[shifted.pc]? = some (coordinateJump 253) := by
    simpa only [← greedyCoordinateProgram_minus_shift] using hstopM
  have hrMinus : ∀ i < m, ∀ r < 8, shifted.memory (8 * i + r) =
      (coordinateMinusRows rows coeffs i).registers r := by
    simpa only [coordinatePlusRows, coordinateMinusRows, cacheShiftedRow_plus_to_minus] using hrM
  have hShifted : CoordinateLayout m (coordinateMinusRows rows coeffs) coeffs s.memory shifted :=
    hReady.transfer hdM hmetaM hrMinus houtM
  have hPlusShifted : shifted.memory (10 * m) = coordinateScoreSum m (coordinatePlusRows rows coeffs) :=
    (houtM _ (by omega)).trans hSavedPlus
  let afterShift : MachineState := {shifted with pc := 253}
  have heJump : execute greedyCoordinateProgram 1 shifted = some afterShift :=
    coordinateJump_execution greedyCoordinateProgram shifted 253 hatShift
  have hAfterShift := hShifted.change_pc 253
  have hBeforeScore : execute greedyCoordinateProgram (tp + 1 + tm + 1) s = some afterShift := by
    exact coordinateExecute_trans _ _ _ _ _ _
      (coordinateExecute_trans _ _ _ _ _ _ (coordinateExecute_trans _ _ _ _ _ _ hePlus heLiteral) heShift) heJump
  have hNMinus : ∀ i < m, (coordinateMinusRows rows coeffs i).N ≠ 0 := hN
  obtain ⟨tn, scored, heN, hstopN, hscoreN, hMemoryN, hdN, hmetaN, htN⟩ :=
    scoreSum_in_caller coordinateBeforeMinusScore coordinateAfterMinusScore (.write 8 10 362)
      m (coordinateMinusRows rows coeffs) afterShift
      (by simp only [coordinate_context_lengths.2.2.2.1, afterShift])
      hAfterShift.dimension hNMinus hAfterShift.storedRows
  have heScore : execute greedyCoordinateProgram tn afterShift = some scored := by
    rw [greedyCoordinateProgram_minus_score]
    exact heN
  have hatScore : greedyCoordinateProgram[scored.pc]? = some (.write 8 10 362) := by
    simpa only [← greedyCoordinateProgram_minus_score] using hstopN
  have hScored : CoordinateLayout m (coordinateMinusRows rows coeffs) coeffs s.memory scored :=
    hAfterShift.same_memory hdN hmetaN hMemoryN
  have hScore : scored.registers 10 = coordinateScoreSum m (coordinateMinusRows rows coeffs) := hscoreN
  have hPlusScored : scored.memory (10 * m) = coordinateScoreSum m (coordinatePlusRows rows coeffs) :=
    (congrFun hMemoryN _).trans hPlusShifted
  let saved : MachineState := {scored with
    pc := 362
    memory := Function.update scored.memory (10 * m + 1) (coordinateScoreSum m (coordinateMinusRows rows coeffs))}
  have heSave : execute greedyCoordinateProgram 1 scored = some saved := by
    simpa only [saved, hScored.minusSlot, hScore] using
      coordinateWrite_execution greedyCoordinateProgram scored 8 10 362 hatScore
  have hSaved : CoordinateLayout m (coordinateMinusRows rows coeffs) coeffs s.memory saved :=
    hScored.write_workspace 362 1 (by omega) (coordinateScoreSum m (coordinateMinusRows rows coeffs))
  refine ⟨tp + 1 + tm + 1 + tn + 1, saved, ?_, rfl, hSaved, ?_, ?_, by omega⟩
  · exact coordinateExecute_trans _ _ _ _ _ _
      (coordinateExecute_trans _ _ _ _ _ _ hBeforeScore heScore) heSave
  · simpa [saved, show 10 * m ≠ 10 * m + 1 by omega] using hPlusScored
  · simp [saved]

theorem greedyCoordinateProgram_halt : greedyCoordinateProgram[401]? = some .halt := by
  simpa [coordinateExitCode] using greedyCoordinateProgram_exit 1 (by omega)

noncomputable def coordinateCompared (s : MachineState) (plusScore minusScore : ℝ) : MachineState :=
  {s with
    pc := if plusScore < minusScore then 402 else 365
    registers := Function.update (Function.update s.registers 0 plusScore) 1 minusScore}

theorem greedyCoordinateProgram_compare (s : MachineState) (m : ℕ) (plusScore minusScore : ℝ)
    (hpc : s.pc = 362) (h7 : s.indices 7 = 10 * m) (h8 : s.indices 8 = 10 * m + 1)
    (hPlus : s.memory (10 * m) = plusScore) (hMinus : s.memory (10 * m + 1) = minusScore) :
    execute greedyCoordinateProgram 3 s = some (coordinateCompared s plusScore minusScore) := by
  have hreadP : greedyCoordinateProgram[362]? = some (.read 0 7 363) := by
    simpa [coordinateComparisonCode] using greedyCoordinateProgram_comparison 0 (by omega)
  have hreadM : greedyCoordinateProgram[363]? = some (.read 1 8 364) := by
    simpa [coordinateComparisonCode] using greedyCoordinateProgram_comparison 1 (by omega)
  have hbranch : greedyCoordinateProgram[364]? = some (.branchLT 0 1 402 365) := by
    simpa [coordinateComparisonCode] using greedyCoordinateProgram_comparison 2 (by omega)
  simp [execute, step, hpc, hreadP, hreadM, hbranch, h7, h8, hPlus, hMinus, coordinateCompared]

theorem greedyCoordinateProgram_minus_selected (m : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℂ)
    (memory : ℕ → ℝ) (s : MachineState) (hpc : s.pc = 362)
    (hLayout : CoordinateLayout m (coordinateMinusRows rows coeffs) coeffs memory s)
    (hPlus : s.memory (10 * m) = coordinateScoreSum m (coordinatePlusRows rows coeffs))
    (hMinus : s.memory (10 * m + 1) = coordinateScoreSum m (coordinateMinusRows rows coeffs))
    (hBetter : coordinateScoreSum m (coordinatePlusRows rows coeffs) <
      coordinateScoreSum m (coordinateMinusRows rows coeffs)) :
    ∃ s' : MachineState,
      execute greedyCoordinateProgram 5 s = some s' ∧ Halted greedyCoordinateProgram s' ∧
      CoordinateLayout m (coordinateMinusRows rows coeffs) coeffs memory s' ∧
      s'.memory (10 * m) = coordinateScoreSum m (coordinatePlusRows rows coeffs) ∧
      s'.memory (10 * m + 1) = coordinateScoreSum m (coordinateMinusRows rows coeffs) ∧
      s'.memory (10 * m + 2) = -1 := by
  let compared := coordinateCompared s (coordinateScoreSum m (coordinatePlusRows rows coeffs))
    (coordinateScoreSum m (coordinateMinusRows rows coeffs))
  have heCompare := greedyCoordinateProgram_compare s m _ _ hpc hLayout.plusSlot hLayout.minusSlot hPlus hMinus
  have hpCompared : compared.pc = 402 := by simp [compared, coordinateCompared, hBetter]
  have hCompared : CoordinateLayout m (coordinateMinusRows rows coeffs) coeffs memory compared :=
    hLayout.same_memory hLayout.dimension (fun _ _ => rfl) rfl
  have hatLiteral : greedyCoordinateProgram[compared.pc]? = some (.literal 10 (-1) 403) := by
    rw [hpCompared]
    simpa [coordinateExitCode] using greedyCoordinateProgram_exit 2 (by omega)
  let signed : MachineState := {compared with pc := 403, registers := Function.update compared.registers 10 (-1)}
  have heLiteral : execute greedyCoordinateProgram 1 compared = some signed := by
    simpa [signed] using coordinateLiteral_execution greedyCoordinateProgram compared 10 403 (-1) hatLiteral
  have hSigned : CoordinateLayout m (coordinateMinusRows rows coeffs) coeffs memory signed := by
    simpa [signed] using hCompared.literal 403 10 (-1)
  have hatWrite : greedyCoordinateProgram[signed.pc]? = some (.write 9 10 401) := by
    simpa [signed, coordinateExitCode] using greedyCoordinateProgram_exit 3 (by omega)
  let final : MachineState := {signed with pc := 401, memory := Function.update signed.memory (10 * m + 2) (-1)}
  have heWrite : execute greedyCoordinateProgram 1 signed = some final := by
    simpa [final, signed, hCompared.signSlot] using
      coordinateWrite_execution greedyCoordinateProgram signed 9 10 401 hatWrite
  have hFinal : CoordinateLayout m (coordinateMinusRows rows coeffs) coeffs memory final :=
    hSigned.write_workspace 401 2 (by omega) (-1)
  refine ⟨final, ?_, ?_, hFinal, ?_, ?_, ?_⟩
  · exact coordinateExecute_trans _ _ _ _ _ _
      (coordinateExecute_trans _ _ _ _ _ _ heCompare heLiteral) heWrite
  · simpa only [Halted, final] using greedyCoordinateProgram_halt
  · simpa [final, signed, compared, coordinateCompared, show 10 * m ≠ 10 * m + 2 by omega] using hPlus
  · simpa [final, signed, compared, coordinateCompared, show 10 * m + 1 ≠ 10 * m + 2 by omega] using hMinus
  · simp [final]

theorem greedyCoordinateProgram_plus_selected (m : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℂ)
    (memory : ℕ → ℝ) (s : MachineState) (hpc : s.pc = 362)
    (hLayout : CoordinateLayout m (coordinateMinusRows rows coeffs) coeffs memory s)
    (hPlus : s.memory (10 * m) = coordinateScoreSum m (coordinatePlusRows rows coeffs))
    (hMinus : s.memory (10 * m + 1) = coordinateScoreSum m (coordinateMinusRows rows coeffs))
    (hBetter : coordinateScoreSum m (coordinateMinusRows rows coeffs) ≤
      coordinateScoreSum m (coordinatePlusRows rows coeffs)) :
    ∃ (t : ℕ) (s' : MachineState),
      execute greedyCoordinateProgram t s = some s' ∧ Halted greedyCoordinateProgram s' ∧
      CoordinateLayout m (coordinatePlusRows rows coeffs) coeffs memory s' ∧
      s'.memory (10 * m) = coordinateScoreSum m (coordinatePlusRows rows coeffs) ∧
      s'.memory (10 * m + 1) = coordinateScoreSum m (coordinateMinusRows rows coeffs) ∧
      s'.memory (10 * m + 2) = 1 ∧ t ≤ 27 * m + 13 := by
  let compared := coordinateCompared s (coordinateScoreSum m (coordinatePlusRows rows coeffs))
    (coordinateScoreSum m (coordinateMinusRows rows coeffs))
  have heCompare := greedyCoordinateProgram_compare s m _ _ hpc hLayout.plusSlot hLayout.minusSlot hPlus hMinus
  have hpCompared : compared.pc = 365 := by simp [compared, coordinateCompared, not_lt_of_ge hBetter]
  have hCompared : CoordinateLayout m (coordinateMinusRows rows coeffs) coeffs memory compared :=
    hLayout.same_memory hLayout.dimension (fun _ _ => rfl) rfl
  have hatLiteral : greedyCoordinateProgram[compared.pc]? = some (.literal 10 2 366) := by
    rw [hpCompared]
    simpa [coordinateComparisonCode] using greedyCoordinateProgram_comparison 3 (by omega)
  let restoreReady : MachineState := {compared with pc := 366, registers := Function.update compared.registers 10 2}
  have heLiteral : execute greedyCoordinateProgram 1 compared = some restoreReady := by
    simpa [restoreReady] using coordinateLiteral_execution greedyCoordinateProgram compared 10 366 2 hatLiteral
  have hReady : CoordinateLayout m (coordinateMinusRows rows coeffs) coeffs memory restoreReady := by
    simpa [restoreReady] using hCompared.literal 366 10 2
  obtain ⟨tr, restored, heR, hstopR, hrR, houtR, hdR, hmetaR, htR⟩ :=
    populationShift_in_caller coordinateBeforeRestore coordinateExitCode (.literal 10 1 400)
      m (coordinateMinusRows rows coeffs) coeffs 2 restoreReady
      (by simp only [coordinate_context_lengths.2.2.2.2.1, restoreReady]) hReady.dimension
      (by simp [restoreReady]) hReady.storedRows hReady.coefficients
  have heRestore : execute greedyCoordinateProgram tr restoreReady = some restored := by
    rw [greedyCoordinateProgram_restore]
    exact heR
  have hatRestore : greedyCoordinateProgram[restored.pc]? = some (.literal 10 1 400) := by
    simpa only [← greedyCoordinateProgram_restore] using hstopR
  have hrPlus : ∀ i < m, ∀ r < 8, restored.memory (8 * i + r) =
      (coordinatePlusRows rows coeffs i).registers r := by
    simpa only [coordinateMinusRows, coordinatePlusRows, cacheShiftedRow_minus_to_plus] using hrR
  have hRestored : CoordinateLayout m (coordinatePlusRows rows coeffs) coeffs memory restored :=
    hReady.transfer hdR hmetaR hrPlus houtR
  have hPlusRestored : restored.memory (10 * m) = coordinateScoreSum m (coordinatePlusRows rows coeffs) :=
    (houtR _ (by omega)).trans hPlus
  have hMinusRestored : restored.memory (10 * m + 1) = coordinateScoreSum m (coordinateMinusRows rows coeffs) :=
    (houtR _ (by omega)).trans hMinus
  let signed : MachineState := {restored with pc := 400, registers := Function.update restored.registers 10 1}
  have heSign : execute greedyCoordinateProgram 1 restored = some signed := by
    simpa [signed] using coordinateLiteral_execution greedyCoordinateProgram restored 10 400 1 hatRestore
  have hSigned : CoordinateLayout m (coordinatePlusRows rows coeffs) coeffs memory signed := by
    simpa [signed] using hRestored.literal 400 10 1
  have hatWrite : greedyCoordinateProgram[signed.pc]? = some (.write 9 10 401) := by
    simpa [signed, coordinateExitCode] using greedyCoordinateProgram_exit 0 (by omega)
  let final : MachineState := {signed with pc := 401, memory := Function.update signed.memory (10 * m + 2) 1}
  have heWrite : execute greedyCoordinateProgram 1 signed = some final := by
    simpa [final, signed, hRestored.signSlot] using
      coordinateWrite_execution greedyCoordinateProgram signed 9 10 401 hatWrite
  have hFinal : CoordinateLayout m (coordinatePlusRows rows coeffs) coeffs memory final :=
    hSigned.write_workspace 401 2 (by omega) 1
  refine ⟨3 + 1 + tr + 1 + 1, final, ?_, ?_, hFinal, ?_, ?_, ?_, by omega⟩
  · exact coordinateExecute_trans _ _ _ _ _ _
      (coordinateExecute_trans _ _ _ _ _ _
        (coordinateExecute_trans _ _ _ _ _ _ (coordinateExecute_trans _ _ _ _ _ _ heCompare heLiteral) heRestore) heSign) heWrite
  · simpa only [Halted, final] using greedyCoordinateProgram_halt
  · simpa [final, signed, show 10 * m ≠ 10 * m + 2 by omega] using hPlusRestored
  · simpa [final, signed, show 10 * m + 1 ≠ 10 * m + 2 by omega] using hMinusRestored
  · simp [final]

theorem greedyCoordinateProgram_index_writes : programIndexWritesBelow greedyCoordinateProgram 10 := by
  unfold programIndexWritesBelow
  set_option maxRecDepth 4096 in
    decide

/-- A full deterministic greedy coordinate decision: update plus once, compute
and save its potential, shift to minus without changing moments, compute/save
minus, compare, restore plus on a tie, and record ±1. All memory/control work is
included in the uniform bound. Initialization and the outer sign loop are not
part of this one-coordinate result. -/
theorem greedyCoordinateProgram_correct (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℂ) (s : MachineState) (hpc : s.pc = 0) (hm : s.indices 0 = m)
    (hN : ∀ i < m, (rows i).N ≠ 0)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r)
    (hCoeffs : ∀ i < m, s.memory (8 * m + 2 * i) = (coeffs i).re ∧
      s.memory (8 * m + 2 * i + 1) = (coeffs i).im) :
    ∃ (t : ℕ) (s' : MachineState),
      execute greedyCoordinateProgram t s = some s' ∧ Halted greedyCoordinateProgram s' ∧
      CoordinateLayout m (coordinateChosenRows m rows coeffs) coeffs s.memory s' ∧
      s'.memory (10 * m) = coordinateScoreSum m (coordinatePlusRows rows coeffs) ∧
      s'.memory (10 * m + 1) = coordinateScoreSum m (coordinateMinusRows rows coeffs) ∧
      s'.memory (10 * m + 2) = coordinateChosenSign m rows coeffs ∧
      (∀ r, 10 ≤ r → s'.indices r = s.indices r) ∧
      coordinateScoreSum m rows ≤ coordinateScoreSum m (coordinateChosenRows m rows coeffs) ∧
      t ≤ 359 * m + 47 := by
  obtain ⟨tp, prepared, heP, hpP, hLayout, hPlus, hMinus, htP⟩ :=
    greedyCoordinateProgram_candidates_saved m rows coeffs s hpc hm hN hRows hCoeffs
  by_cases hChoose : coordinateScoreSum m (coordinateMinusRows rows coeffs) ≤
      coordinateScoreSum m (coordinatePlusRows rows coeffs)
  · obtain ⟨tc, final, heC, hh, hFinal, hPlusFinal, hMinusFinal, hSign, htC⟩ :=
      greedyCoordinateProgram_plus_selected m rows coeffs s.memory prepared hpP hLayout hPlus hMinus hChoose
    have he : execute greedyCoordinateProgram (tp + tc) s = some final :=
      coordinateExecute_trans _ _ _ _ _ _ heP heC
    refine ⟨tp + tc, final, he, hh, ?_, hPlusFinal, hMinusFinal, ?_, ?_,
      coordinateChosenRows_nondecreasing m rows coeffs, by omega⟩
    · simpa only [coordinateChosenRows, hChoose, ite_true] using hFinal
    · simpa only [coordinateChosenSign, hChoose, ite_true] using hSign
    · exact execute_keeps_large_indices greedyCoordinateProgram 10 (tp + tc) s final
        greedyCoordinateProgram_index_writes he
  · have hBetter : coordinateScoreSum m (coordinatePlusRows rows coeffs) <
        coordinateScoreSum m (coordinateMinusRows rows coeffs) := lt_of_not_ge hChoose
    obtain ⟨final, heC, hh, hFinal, hPlusFinal, hMinusFinal, hSign⟩ :=
      greedyCoordinateProgram_minus_selected m rows coeffs s.memory prepared hpP hLayout hPlus hMinus hBetter
    have he : execute greedyCoordinateProgram (tp + 5) s = some final :=
      coordinateExecute_trans _ _ _ _ _ _ heP heC
    refine ⟨tp + 5, final, he, hh, ?_, hPlusFinal, hMinusFinal, ?_, ?_,
      coordinateChosenRows_nondecreasing m rows coeffs, by omega⟩
    · simpa only [coordinateChosenRows, hChoose, ite_false] using hFinal
    · simpa only [coordinateChosenSign, hChoose, ite_false] using hSign
    · exact execute_keeps_large_indices greedyCoordinateProgram 10 (tp + 5) s final
        greedyCoordinateProgram_index_writes he

theorem greedyCoordinate_in_caller (before after : Program) (stop : Instruction)
    (m : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℂ) (s : MachineState)
    (hpc : s.pc = before.length) (hm : s.indices 0 = m) (hN : ∀ i < m, (rows i).N ≠ 0)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r)
    (hCoeffs : ∀ i < m, s.memory (8 * m + 2 * i) = (coeffs i).re ∧
      s.memory (8 * m + 2 * i + 1) = (coeffs i).im) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (embedProgram before greedyCoordinateProgram after stop) t s = some s' ∧
      (embedProgram before greedyCoordinateProgram after stop)[s'.pc]? = some stop ∧
      CoordinateLayout m (coordinateChosenRows m rows coeffs) coeffs s.memory s' ∧
      s'.memory (10 * m + 2) = coordinateChosenSign m rows coeffs ∧
      (∀ r, 10 ≤ r → s'.indices r = s.indices r) ∧ t ≤ 359 * m + 47 := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hLayout, hPlus, hMinus, hSign, hMeta, hGain, ht⟩ :=
    greedyCoordinateProgram_correct m rows coeffs source rfl hm hN hRows hCoeffs
  have hstart : relocateState before.length source = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, source]
  refine ⟨t, relocateState before.length final, ?_, ?_, ?_, hSign, hMeta, ht⟩
  · simpa only [hstart] using embedProgram_execute before greedyCoordinateProgram after stop t source final he
  · exact embedProgram_halt_target before greedyCoordinateProgram after stop final hh
  · exact hLayout.change_pc (before.length + final.pc)

/-! Original coefficient-column fetching with exact memory and pointer frames. -/

/-- Copy the current 2m real coefficient words to [8m,10m). The original source
pointer is supplied in caller index13, beyond every private index destination. -/
def copyColumnProgram : Program := [
  .indexLiteral 1 0 1,
  .indexLiteral 2 1 2,
  .indexLiteral 6 2 3,
  .indexMul 4 0 6 4,
  .indexLiteral 6 8 5,
  .indexMul 3 0 6 6,
  .indexLiteral 6 0 7,
  .indexAdd 5 13 6 8,
  .indexBranchLT 1 4 9 14,
  .read 8 5 10,
  .write 3 8 11,
  .indexAdd 5 5 2 12,
  .indexAdd 3 3 2 13,
  .indexAdd 1 1 2 8,
  .halt]

theorem copyColumnProgram_length : copyColumnProgram.length = 15 := by rfl

noncomputable def copyColumnRound (s : MachineState) (v : ℝ) : MachineState :=
  {s with
    pc := 13
    registers := Function.update s.registers 8 v
    indices := Function.update (Function.update s.indices 5 (s.indices 5 + 1)) 3 (s.indices 3 + 1)
    memory := Function.update s.memory (s.indices 3) v}

theorem copyColumnProgram_body (s : MachineState) (v : ℝ) (hpc : s.pc = 9)
    (h1 : s.indices 2 = 1) (hv : s.memory (s.indices 5) = v) :
    execute copyColumnProgram 4 s = some (copyColumnRound s v) := by
  simp [execute, step, copyColumnProgram, hpc, h1, hv, copyColumnRound]

noncomputable def copyColumnInvariant (m source : ℕ) (memory : ℕ → ℝ)
    (j : ℕ) (s : MachineState) : Prop :=
  s.indices 3 = 8 * m + j ∧ s.indices 5 = source + j ∧ s.indices 6 = 0 ∧
    s.memory = memoryBlockWrite memory (8 * m) j (fun r => memory (source + r))

theorem copyColumnProgram_loop (m source : ℕ) (memory : ℕ → ℝ) (hsource : 10 * m ≤ source)
    (s : MachineState) (hpc : s.pc = 8) (hzero : s.indices 1 = 0)
    (hlimit : s.indices 4 = 2 * m) (h1 : s.indices 2 = 1)
    (hInv : copyColumnInvariant m source memory 0 s) :
    ∃ (t : ℕ) (s' : MachineState),
      execute copyColumnProgram t s = some s' ∧ Halted copyColumnProgram s' ∧
      s'.indices 5 = source + 2 * m ∧ s'.indices 6 = 0 ∧
      s'.memory = memoryBlockWrite memory (8 * m) (2 * m) (fun r => memory (source + r)) ∧
      t ≤ 12 * m + 1 := by
  have hguard : copyColumnProgram[8]? = some (.indexBranchLT 1 4 9 14) := rfl
  have hinc : copyColumnProgram[13]? = some (.indexAdd 1 1 2 8) := rfl
  have hbody : ∀ (j : ℕ) (a : MachineState), j < 2 * m → a.pc = 8 →
      a.indices 1 = j → a.indices 4 = 2 * m → a.indices 2 = 1 → copyColumnInvariant m source memory j a →
      ∃ (t : ℕ) (b : MachineState),
        execute copyColumnProgram t {a with pc := 9} = some b ∧ t ≤ 4 ∧
        b.pc = 13 ∧ b.indices 1 = j ∧ b.indices 4 = 2 * m ∧ b.indices 2 = 1 ∧
        copyColumnInvariant m source memory (j + 1) (countedLoopBump b 1 2 8) := by
    intro j a hj hp hc hl ho hi
    rcases hi with ⟨hDest, hSrc, hZero, hMemory⟩
    have hvalue : a.memory (a.indices 5) = memory (source + j) := by
      rw [hSrc, hMemory]
      exact memoryBlockWrite_outside memory (8 * m) j (fun r => memory (source + r))
        (source + j) (Or.inr (by omega))
    let b := copyColumnRound {a with pc := 9} (memory (source + j))
    have he := copyColumnProgram_body {a with pc := 9} (memory (source + j)) rfl ho hvalue
    refine ⟨4, b, he, le_rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simpa [b, copyColumnRound] using hc
    · simpa [b, copyColumnRound] using hl
    · simpa [b, copyColumnRound] using ho
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [b, copyColumnRound, countedLoopBump, hDest, Nat.add_assoc]
      · simp [b, copyColumnRound, countedLoopBump, hSrc, Nat.add_assoc]
      · simpa [b, copyColumnRound, countedLoopBump] using hZero
      · change Function.update a.memory (a.indices 3) (memory (source + j)) = _
        rw [hMemory, hDest, memoryBlockWrite_succ]
  obtain ⟨t, s', he, hp, hc, hl, ho, hi, ht⟩ := countedLoop_execution copyColumnProgram
    1 4 2 8 9 13 14 (2 * m) 4 (by omega) (by omega) hguard hinc
    (copyColumnInvariant m source memory) hbody (2 * m) 0 s (by omega) hpc hzero hlimit h1 hInv
  rcases hi with ⟨hDest, hSrc, hZero, hMemory⟩
  exact ⟨t, s', he, by simpa [Halted, hp, copyColumnProgram] using (rfl : copyColumnProgram[14]? = some .halt),
    hSrc, hZero, hMemory, by omega⟩

noncomputable def copyColumnMid (s : MachineState) (m : ℕ) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update (Function.update (Function.update
      s.indices 1 0) 2 1) 6 2) 4 (2 * m)}

noncomputable def copyColumnReady (s : MachineState) (m source : ℕ) : MachineState :=
  {s with
    pc := 8
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.indices 1 0) 2 1) 4 (2 * m)) 3 (8 * m)) 6 0) 5 source}

theorem copyColumnProgram_setup_first (s : MachineState) (m : ℕ)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) :
    execute copyColumnProgram 4 s = some (copyColumnMid s m) := by
  simp [execute, step, copyColumnProgram, hpc, hm, copyColumnMid, Nat.mul_comm]

theorem copyColumnProgram_setup_second (s : MachineState) (m source : ℕ)
    (hm : s.indices 0 = m) (hs : s.indices 13 = source) :
    execute copyColumnProgram 4 (copyColumnMid s m) = some (copyColumnReady s m source) := by
  simp [execute, step, copyColumnProgram, hm, hs, copyColumnMid, copyColumnReady, Nat.mul_comm]
  funext r
  simp [Function.update_apply]
  split_ifs <;> simp_all

theorem copyColumnProgram_setup (s : MachineState) (m source : ℕ)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hs : s.indices 13 = source) :
    execute copyColumnProgram 8 s = some (copyColumnReady s m source) := by
  rw [show 8 = 4 + 4 by rfl, execute_add, copyColumnProgram_setup_first s m hpc hm, Option.bind_some]
  exact copyColumnProgram_setup_second s m source hm hs

theorem copyColumnProgram_keeps_dimension : programKeepsIndex copyColumnProgram 0 := by
  unfold programKeepsIndex
  decide

theorem copyColumnProgram_index_writes : programIndexWritesBelow copyColumnProgram 7 := by
  unfold programIndexWritesBelow
  decide

/-- A uniform actual column fetch, including all pointer/counter setup and copy
control. Every cell outside the 2m-word destination stays fixed; in particular
the cache, workspace and original coefficient source are preserved. -/
theorem copyColumnProgram_correct (m source : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hs : s.indices 13 = source) (hsource : 10 * m ≤ source) :
    ∃ (t : ℕ) (s' : MachineState),
      execute copyColumnProgram t s = some s' ∧ Halted copyColumnProgram s' ∧
      (∀ j < 2 * m, s'.memory (8 * m + j) = s.memory (source + j)) ∧
      (∀ k, k < 8 * m ∨ 10 * m ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ s'.indices 5 = source + 2 * m ∧ s'.indices 6 = 0 ∧
      (∀ r, 7 ≤ r → s'.indices r = s.indices r) ∧ t ≤ 12 * m + 9 := by
  have hInv : copyColumnInvariant m source s.memory 0 (copyColumnReady s m source) := by
    simp [copyColumnInvariant, copyColumnReady, memoryBlockWrite_zero]
  obtain ⟨t, final, he, hh, hSrc, hZero, hMemory, ht⟩ := copyColumnProgram_loop m source s.memory hsource
    (copyColumnReady s m source) rfl (by simp [copyColumnReady]) (by simp [copyColumnReady])
    (by simp [copyColumnReady]) hInv
  have hExec : execute copyColumnProgram (8 + t) s = some final := by
    rw [execute_add, copyColumnProgram_setup s m source hpc hm hs, Option.bind_some]
    exact he
  refine ⟨8 + t, final, hExec, hh, ?_, ?_, ?_, hSrc, hZero, ?_, by omega⟩
  · intro j hj
    rw [hMemory]
    exact memoryBlockWrite_inside s.memory (8 * m) (2 * m) (fun r => s.memory (source + r)) j hj
  · intro k hk
    rw [hMemory]
    exact memoryBlockWrite_outside s.memory (8 * m) (2 * m) (fun r => s.memory (source + r)) k (by omega)
  · exact (execute_keeps_index copyColumnProgram 0 (8 + t) s final copyColumnProgram_keeps_dimension hExec).trans hm
  · exact execute_keeps_large_indices copyColumnProgram 7 (8 + t) s final copyColumnProgram_index_writes hExec

theorem copyColumn_in_caller (before after : Program) (stop : Instruction)
    (m source : ℕ) (s : MachineState) (hpc : s.pc = before.length)
    (hm : s.indices 0 = m) (hs : s.indices 13 = source) (hsource : 10 * m ≤ source) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (embedProgram before copyColumnProgram after stop) t s = some s' ∧
      (embedProgram before copyColumnProgram after stop)[s'.pc]? = some stop ∧
      (∀ j < 2 * m, s'.memory (8 * m + j) = s.memory (source + j)) ∧
      (∀ k, k < 8 * m ∨ 10 * m ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ s'.indices 5 = source + 2 * m ∧ s'.indices 6 = 0 ∧
      (∀ r, 7 ≤ r → s'.indices r = s.indices r) ∧ t ≤ 12 * m + 9 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hWords, hOutside, hDimension, hSource, hZero, hMeta, ht⟩ :=
    copyColumnProgram_correct m source initial rfl hm hs hsource
  have hstart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨t, relocateState before.length final, ?_, ?_, hWords, hOutside,
    hDimension, hSource, hZero, hMeta, ht⟩
  · simpa only [hstart] using embedProgram_execute before copyColumnProgram after stop t initial final he
  · exact embedProgram_halt_target before copyColumnProgram after stop final hh

/-- The caller saves the advanced source pointer before a later subroutine
reuses low index registers. The continuation instruction is charged here. -/
theorem copyColumn_in_caller_and_advance (before after : Program) (target : ℕ)
    (m source : ℕ) (s : MachineState) (hpc : s.pc = before.length)
    (hm : s.indices 0 = m) (hs : s.indices 13 = source) (hsource : 10 * m ≤ source) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (embedProgram before copyColumnProgram after (.indexAdd 13 5 6 target)) t s = some s' ∧
      s'.pc = target ∧
      (∀ j < 2 * m, s'.memory (8 * m + j) = s.memory (source + j)) ∧
      (∀ k, k < 8 * m ∨ 10 * m ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ s'.indices 13 = source + 2 * m ∧
      (∀ r, 7 ≤ r → r ≠ 13 → s'.indices r = s.indices r) ∧ t ≤ 12 * m + 10 := by
  obtain ⟨t, copied, he, hat, hWords, hOutside, hDimension, hSource, hZero, hMeta, ht⟩ :=
    copyColumn_in_caller before after (.indexAdd 13 5 6 target) m source s hpc hm hs hsource
  let final : MachineState := {copied with
    pc := target
    indices := Function.update copied.indices 13 (source + 2 * m)}
  have heAdvance : execute (embedProgram before copyColumnProgram after (.indexAdd 13 5 6 target)) 1 copied =
      some final := by
    simp [execute, step, hat, hSource, hZero, final]
  refine ⟨t + 1, final, ?_, rfl, hWords, hOutside, ?_, ?_, ?_, by omega⟩
  · rw [execute_add, he, Option.bind_some]
    exact heAdvance
  · simpa [final] using hDimension
  · simp [final]
  · intro r hr hne
    simpa [final, hne] using hMeta r hr

/-! Uniform outer coordinate loop with recorded signs and protected original coefficients. -/

open scoped BigOperators

/-- Original columns start after all three greedy workspace cells. -/
def outerCoefficientBase (m : ℕ) : ℕ := 10 * m + 3

def outerSignBase (m n : ℕ) : ℕ := outerCoefficientBase m + 2 * m * n

noncomputable def outerRows (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) : ℕ → ℕ → SignScoreRow
  | 0 => rows
  | j + 1 => coordinateChosenRows m (outerRows m rows coeffs j) (coeffs j)

noncomputable def outerSign (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j : ℕ) : ℝ :=
  coordinateChosenSign m (outerRows m rows coeffs j) (coeffs j)

theorem outerRows_normalizer (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j i : ℕ) :
    (outerRows m rows coeffs j i).N = (rows i).N := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [outerRows, coordinateChosenRows]
    split <;> simpa [coordinatePlusRows, coordinateMinusRows, cacheAdvancedRow] using ih

theorem outerSign_is_sign (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j : ℕ) :
    outerSign m rows coeffs j = 1 ∨ outerSign m rows coeffs j = -1 := by
  unfold outerSign coordinateChosenSign
  split <;> simp

theorem outerRows_score_nondecreasing (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j : ℕ) :
    coordinateScoreSum m rows ≤ coordinateScoreSum m (outerRows m rows coeffs j) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact ih.trans (coordinateChosenRows_nondecreasing m _ _)

def outerPrefix : Program := [
  .indexLiteral 10 1 1,
  .indexLiteral 11 0 2,
  .indexLiteral 6 10 3,
  .indexMul 13 0 6 4,
  .indexLiteral 6 3 5,
  .indexAdd 13 13 6 6,
  .indexLiteral 6 2 7,
  .indexMul 5 12 0 8,
  .indexMul 5 5 6 9,
  .indexAdd 14 13 5 10,
  .indexBranchLT 11 12 11 433]

def outerCopyCode : Program :=
  copyColumnProgram.map (relocateInstruction 11 (.indexAdd 13 5 6 26))

def outerGreedyCode : Program :=
  greedyCoordinateProgram.map (relocateInstruction 26 (.read 8 9 430))

def outerExitCode : Program := [
  .write 14 8 431,
  .indexAdd 14 14 10 432,
  .indexAdd 11 11 10 10,
  .halt]

def outerBeforeGreedy : Program := outerPrefix ++ outerCopyCode

/-- A uniform loop over stored complex columns, recording each sign permanently.
The initial cache is supplied; this program does not initialize its moments. -/
def outerSignsProgram : Program := outerBeforeGreedy ++ outerGreedyCode ++ outerExitCode

theorem outer_context_lengths :
    outerPrefix.length = 11 ∧ outerBeforeGreedy.length = 26 ∧
    outerSignsProgram.length = 434 := by
  simp [outerPrefix, outerBeforeGreedy, outerSignsProgram, outerCopyCode,
    outerGreedyCode, outerExitCode, copyColumnProgram_length, coordinate_context_lengths.2.2.2.2.2]

theorem outerSignsProgram_copy :
    outerSignsProgram = embedProgram outerPrefix copyColumnProgram
      (outerGreedyCode ++ outerExitCode) (.indexAdd 13 5 6 26) := by
  simp only [outerSignsProgram, outerBeforeGreedy, outerCopyCode, embedProgram,
    outer_context_lengths.1, List.append_assoc]

theorem outerSignsProgram_greedy :
    outerSignsProgram = embedProgram outerBeforeGreedy greedyCoordinateProgram
      outerExitCode (.read 8 9 430) := by
  simp only [outerSignsProgram, outerGreedyCode, embedProgram, outer_context_lengths.2.1]

theorem outerSignsProgram_prefix (j : ℕ) (hj : j < 11) :
    outerSignsProgram[j]? = outerPrefix[j]? := by
  rw [outerSignsProgram_copy]
  unfold embedProgram
  rw [List.append_assoc]
  exact List.getElem?_append_left (by simpa only [outer_context_lengths.1] using hj)

theorem outerSignsProgram_exit (j : ℕ) (hj : j < 4) :
    outerSignsProgram[430 + j]? = outerExitCode[j]? := by
  have hlen : (outerBeforeGreedy ++ outerGreedyCode).length = 430 := by
    simp [outer_context_lengths.2.1, outerGreedyCode, coordinate_context_lengths.2.2.2.2.2]
  have hp : outerSignsProgram = (outerBeforeGreedy ++ outerGreedyCode) ++ outerExitCode ++ [] := by
    simp only [outerSignsProgram, List.append_nil]
  simpa only [hlen] using coordinateSegment_lookup outerSignsProgram _ _ _ hp j
    (by simpa [outerExitCode] using hj)

structure OuterLayout (m n : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (memory : ℕ → ℝ) (j : ℕ) (s : MachineState) : Prop where
  dimension : s.indices 0 = m
  one : s.indices 10 = 1
  counter : s.indices 11 = j
  limit : s.indices 12 = n
  source : s.indices 13 = outerCoefficientBase m + 2 * m * j
  signPointer : s.indices 14 = outerSignBase m n + j
  storedRows : ∀ i < m, ∀ r < 8,
    s.memory (8 * i + r) = (outerRows m rows coeffs j i).registers r
  original : ∀ k, outerCoefficientBase m ≤ k → k < outerSignBase m n → s.memory k = memory k
  signs : ∀ i < j, s.memory (outerSignBase m n + i) = outerSign m rows coeffs i
  tail : ∀ k, outerSignBase m n + j ≤ k → s.memory k = memory k

noncomputable def outerSetupMid (s : MachineState) (m : ℕ) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update (Function.update (Function.update s.indices
      10 1) 11 0) 13 (10 * m)) 6 3}

noncomputable def outerReady (s : MachineState) (m n : ℕ) : MachineState :=
  {s with
    pc := 10
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.indices 10 1) 11 0) 6 2)
      13 (outerCoefficientBase m)) 5 (2 * m * n)) 14 (outerSignBase m n)}

theorem outerSignsProgram_setup_first (s : MachineState) (m : ℕ)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) :
    execute outerSignsProgram 5 s = some (outerSetupMid s m) := by
  have hp0 := outerSignsProgram_prefix 0 (by omega)
  have hp1 := outerSignsProgram_prefix 1 (by omega)
  have hp2 := outerSignsProgram_prefix 2 (by omega)
  have hp3 := outerSignsProgram_prefix 3 (by omega)
  have hp4 := outerSignsProgram_prefix 4 (by omega)
  simp [execute, step, hpc, hp0, hp1, hp2, hp3, hp4, outerPrefix, hm, outerSetupMid, Nat.mul_comm]
  funext r
  simp [Function.update_apply]
  split_ifs <;> simp_all

theorem outerSignsProgram_setup_second (s : MachineState) (m n : ℕ)
    (hm : s.indices 0 = m) (hn : s.indices 12 = n) :
    execute outerSignsProgram 5 (outerSetupMid s m) = some (outerReady s m n) := by
  have hp5 := outerSignsProgram_prefix 5 (by omega)
  have hp6 := outerSignsProgram_prefix 6 (by omega)
  have hp7 := outerSignsProgram_prefix 7 (by omega)
  have hp8 := outerSignsProgram_prefix 8 (by omega)
  have hp9 := outerSignsProgram_prefix 9 (by omega)
  simp [execute, step, hp5, hp6, hp7, hp8, hp9, outerPrefix, hm, hn,
    outerSetupMid, outerReady, outerCoefficientBase, outerSignBase, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  funext r
  simp [Function.update_apply]
  split_ifs <;> simp_all

theorem outerSignsProgram_setup (s : MachineState) (m n : ℕ)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hn : s.indices 12 = n) :
    execute outerSignsProgram 10 s = some (outerReady s m n) := by
  rw [show 10 = 5 + 5 by rfl, execute_add, outerSignsProgram_setup_first s m hpc hm, Option.bind_some]
  exact outerSignsProgram_setup_second s m n hm hn

theorem outerReady_layout (m n : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℕ → ℂ)
    (s : MachineState) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r) :
    OuterLayout m n rows coeffs s.memory 0 (outerReady s m n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [outerReady] using hm
  · simp [outerReady]
  · simp [outerReady]
  · simpa [outerReady] using hn
  · simp [outerReady]
  · simp [outerReady]
  · exact hRows
  · intros; rfl
  · omega
  · intros; rfl

theorem outer_column_address (m n j i : ℕ) (hj : j < n) (hi : i < m) :
    outerCoefficientBase m ≤ outerCoefficientBase m + 2 * m * j + 2 * i ∧
    outerCoefficientBase m + 2 * m * j + 2 * i + 1 < outerSignBase m n := by
  have hprod := Nat.mul_le_mul_left (2 * m) (show j + 1 ≤ n by omega)
  simp only [Nat.mul_add, Nat.mul_one] at hprod
  unfold outerSignBase
  omega

noncomputable def outerRecorded (s : MachineState) (address : ℕ) (value : ℝ) : MachineState :=
  {s with
    pc := 432
    registers := Function.update s.registers 8 value
    indices := Function.update s.indices 14 (address + 1)
    memory := Function.update s.memory address value}

theorem outerSignsProgram_record (s : MachineState) (address : ℕ) (value : ℝ)
    (hat : outerSignsProgram[s.pc]? = some (.read 8 9 430))
    (hvalue : s.memory (s.indices 9) = value)
    (haddress : s.indices 14 = address) (hone : s.indices 10 = 1) :
    execute outerSignsProgram 3 s = some (outerRecorded s address value) := by
  have hp0 : outerSignsProgram[430]? = some (.write 14 8 431) :=
    outerSignsProgram_exit 0 (by omega)
  have hp1 : outerSignsProgram[431]? = some (.indexAdd 14 14 10 432) :=
    outerSignsProgram_exit 1 (by omega)
  simp [execute, step, hat, hp0, hp1, hvalue, haddress, hone, outerRecorded]

/-- A complete outer body: actual column copy, advanced-pointer save, greedy
decision, permanent sign write and output-pointer increment. The counted loop
separately charges its guard and coordinate-counter increment. -/
theorem outerSignsProgram_body (m n : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (memory : ℕ → ℝ)
    (hN : ∀ i < m, (rows i).N ≠ 0)
    (hTable : ∀ j < n, ∀ i < m,
      memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (coeffs j i).re ∧
      memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (coeffs j i).im)
    (j : ℕ) (s : MachineState) (hj : j < n)
    (hLayout : OuterLayout m n rows coeffs memory j s) :
    ∃ (t : ℕ) (s' : MachineState),
      execute outerSignsProgram t {s with pc := 11} = some s' ∧ t ≤ 371 * m + 60 ∧
      outerSignsProgram[s'.pc]? = some (.indexAdd 11 11 10 10) ∧
      s'.indices 11 = j ∧ s'.indices 12 = n ∧ s'.indices 10 = 1 ∧
      OuterLayout m n rows coeffs memory (j + 1) (countedLoopBump s' 11 10 10) := by
  let source := outerCoefficientBase m + 2 * m * j
  have hsource : 10 * m ≤ source := by dsimp [source, outerCoefficientBase]; omega
  obtain ⟨tc, copied, heCopy, hpCopy, hWords, hOutside, hmCopy, hsCopy, hMetaCopy, htCopy⟩ :=
    copyColumn_in_caller_and_advance outerPrefix (outerGreedyCode ++ outerExitCode) 26
      m source {s with pc := 11} (by rw [outer_context_lengths.1]) hLayout.dimension hLayout.source hsource
  rw [← outerSignsProgram_copy] at heCopy
  have hRows : ∀ i < m, ∀ r < 8,
      copied.memory (8 * i + r) = (outerRows m rows coeffs j i).registers r := by
    intro i hi r hr
    exact (hOutside _ (Or.inl (by omega))).trans (hLayout.storedRows i hi r hr)
  have hCoeffs : ∀ i < m, copied.memory (8 * m + 2 * i) = (coeffs j i).re ∧
      copied.memory (8 * m + 2 * i + 1) = (coeffs j i).im := by
    intro i hi
    have ha := outer_column_address m n j i hj hi
    constructor
    · rw [hWords (2 * i) (by omega)]
      exact (hLayout.original _ ha.1 (by omega)).trans (hTable j hj i hi).1
    · have hw : copied.memory (8 * m + 2 * i + 1) = s.memory (source + 2 * i + 1) := by
        simpa only [Nat.add_assoc] using hWords (2 * i + 1) (by omega)
      rw [hw]
      exact (hLayout.original _ (by omega) ha.2).trans (hTable j hj i hi).2
  obtain ⟨tg, chosen, heGreedy, hatRead, hChosen, hSign, hMetaGreedy, htGreedy⟩ :=
    greedyCoordinate_in_caller outerBeforeGreedy outerExitCode (.read 8 9 430)
      m (outerRows m rows coeffs j) (coeffs j) copied
      (by simpa only [outer_context_lengths.2.1] using hpCopy) hmCopy
      (fun i hi => by rw [outerRows_normalizer]; exact hN i hi) hRows hCoeffs
  rw [← outerSignsProgram_greedy] at heGreedy hatRead
  have hProtected : ∀ k, outerCoefficientBase m ≤ k → chosen.memory k = s.memory k := by
    intro k hk
    exact (hChosen.tail k hk).trans (hOutside k (Or.inr (by dsimp [outerCoefficientBase] at hk; omega)))
  have hMeta : ∀ r, 10 ≤ r → r ≠ 13 → chosen.indices r = s.indices r := by
    intro r hr hn
    exact (hMetaGreedy r hr).trans (hMetaCopy r (by omega) hn)
  have hOne : chosen.indices 10 = 1 := (hMeta 10 (by omega) (by omega)).trans hLayout.one
  have hCounter : chosen.indices 11 = j := (hMeta 11 (by omega) (by omega)).trans hLayout.counter
  have hLimit : chosen.indices 12 = n := (hMeta 12 (by omega) (by omega)).trans hLayout.limit
  have hSource : chosen.indices 13 = outerCoefficientBase m + 2 * m * (j + 1) := by
    rw [hMetaGreedy 13 (by omega), hsCopy]
    dsimp [source]
    ring
  have hSignPointer : chosen.indices 14 = outerSignBase m n + j :=
    (hMeta 14 (by omega) (by omega)).trans hLayout.signPointer
  have hReadValue : chosen.memory (chosen.indices 9) = outerSign m rows coeffs j := by
    rw [hChosen.signSlot]
    exact hSign
  let recorded := outerRecorded chosen (outerSignBase m n + j) (outerSign m rows coeffs j)
  have heRecord : execute outerSignsProgram 3 chosen = some recorded :=
    outerSignsProgram_record chosen _ _ hatRead hReadValue hSignPointer hOne
  have hBase : outerCoefficientBase m ≤ outerSignBase m n := by dsimp [outerSignBase]; omega
  have hNext : OuterLayout m n rows coeffs memory (j + 1) (countedLoopBump recorded 11 10 10) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [recorded, outerRecorded, countedLoopBump] using hChosen.dimension
    · simpa [recorded, outerRecorded, countedLoopBump] using hOne
    · simp [recorded, outerRecorded, countedLoopBump, hCounter, hOne]
    · simpa [recorded, outerRecorded, countedLoopBump] using hLimit
    · simpa [recorded, outerRecorded, countedLoopBump] using hSource
    · simp [recorded, outerRecorded, countedLoopBump, Nat.add_assoc]
    · intro i hi r hr
      have hne : 8 * i + r ≠ outerSignBase m n + j := by dsimp [outerCoefficientBase] at hBase; omega
      simpa [recorded, outerRecorded, countedLoopBump, hne, outerRows] using hChosen.storedRows i hi r hr
    · intro k hk hlt
      have hne : k ≠ outerSignBase m n + j := by omega
      simpa [recorded, outerRecorded, countedLoopBump, hne] using (hProtected k hk).trans (hLayout.original k hk hlt)
    · intro i hi
      by_cases hij : i = j
      · subst i
        simp [recorded, outerRecorded, countedLoopBump]
      · have hil : i < j := by omega
        have hne : outerSignBase m n + i ≠ outerSignBase m n + j := by omega
        change Function.update chosen.memory (outerSignBase m n + j) (outerSign m rows coeffs j)
          (outerSignBase m n + i) = _
        rw [Function.update_of_ne hne]
        exact (hProtected _ (by omega)).trans (hLayout.signs i hil)
    · intro k hk
      have hne : k ≠ outerSignBase m n + j := by omega
      simpa [recorded, outerRecorded, countedLoopBump, hne] using
        (hProtected k (by omega)).trans (hLayout.tail k (by omega))
  refine ⟨tc + tg + 3, recorded, ?_, by omega, ?_, ?_, ?_, ?_, hNext⟩
  · exact coordinateExecute_trans _ _ _ _ _ _ (coordinateExecute_trans _ _ _ _ _ _ heCopy heGreedy) heRecord
  · exact outerSignsProgram_exit 2 (by omega)
  · simpa [recorded, outerRecorded] using hCounter
  · simpa [recorded, outerRecorded] using hLimit
  · simpa [recorded, outerRecorded] using hOne

theorem outerSignsProgram_loop (m n : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (memory : ℕ → ℝ)
    (hN : ∀ i < m, (rows i).N ≠ 0)
    (hTable : ∀ j < n, ∀ i < m,
      memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (coeffs j i).re ∧
      memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (coeffs j i).im)
    (s : MachineState) (hpc : s.pc = 10)
    (hLayout : OuterLayout m n rows coeffs memory 0 s) :
    ∃ (t : ℕ) (s' : MachineState),
      execute outerSignsProgram t s = some s' ∧ Halted outerSignsProgram s' ∧
      OuterLayout m n rows coeffs memory n s' ∧ t ≤ n * (371 * m + 62) + 1 := by
  have hguard : outerSignsProgram[10]? = some (.indexBranchLT 11 12 11 433) :=
    outerSignsProgram_prefix 10 (by omega)
  have hbody : ∀ (j : ℕ) (a : MachineState), j < n → a.pc = 10 →
      a.indices 11 = j → a.indices 12 = n → a.indices 10 = 1 →
      OuterLayout m n rows coeffs memory j a →
      ∃ (t : ℕ) (b : MachineState),
        execute outerSignsProgram t {a with pc := 11} = some b ∧ t ≤ 371 * m + 60 ∧
        outerSignsProgram[b.pc]? = some (.indexAdd 11 11 10 10) ∧
        b.indices 11 = j ∧ b.indices 12 = n ∧ b.indices 10 = 1 ∧
        OuterLayout m n rows coeffs memory (j + 1) (countedLoopBump b 11 10 10) := by
    intro j a hj _ _ _ _ hi
    exact outerSignsProgram_body m n rows coeffs memory hN hTable j a hj hi
  obtain ⟨t, final, he, hp, hc, hl, ho, hi, ht⟩ := countedLoop_execution_at
    outerSignsProgram 11 12 10 10 11 433 n (371 * m + 60) (by omega) (by omega)
    hguard (OuterLayout m n rows coeffs memory) hbody n 0 s (by omega) hpc
    hLayout.counter hLayout.limit hLayout.one hLayout
  refine ⟨t, final, he, ?_, ?_, by omega⟩
  · simpa [Halted, hp, outerExitCode] using outerSignsProgram_exit 3 (by omega)
  · exact ⟨hi.dimension, hi.one, hi.counter, hi.limit, hi.source, hi.signPointer,
      hi.storedRows, hi.original, hi.signs, hi.tail⟩

set_option maxRecDepth 8192 in
theorem outerSignsProgram_index_writes : programIndexWritesBelow outerSignsProgram 15 := by
  unfold programIndexWritesBelow
  decide

/-- All n deterministic signs and their matching final cache are produced by one
fixed program. All original coefficients survive; future memory after the n
signs is untouched. The supplied cache and original energies are assumptions. -/
theorem outerSignsProgram_correct (m n : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (s : MachineState)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hN : ∀ i < m, (rows i).N ≠ 0)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r)
    (hTable : ∀ j < n, ∀ i < m,
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (coeffs j i).re ∧
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (coeffs j i).im) :
    ∃ (t : ℕ) (s' : MachineState),
      execute outerSignsProgram t s = some s' ∧ Halted outerSignsProgram s' ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) = (outerRows m rows coeffs n i).registers r) ∧
      (∀ j < n, s'.memory (outerSignBase m n + j) = outerSign m rows coeffs j) ∧
      (∀ k, outerCoefficientBase m ≤ k → k < outerSignBase m n → s'.memory k = s.memory k) ∧
      (∀ k, outerSignBase m n + n ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ s'.indices 11 = n ∧ s'.indices 12 = n ∧
      (∀ r, 15 ≤ r → s'.indices r = s.indices r) ∧
      coordinateScoreSum m rows ≤ coordinateScoreSum m (outerRows m rows coeffs n) ∧
      t ≤ n * (371 * m + 62) + 11 := by
  obtain ⟨t, final, he, hh, hi, ht⟩ := outerSignsProgram_loop m n rows coeffs s.memory hN hTable
    (outerReady s m n) rfl (outerReady_layout m n rows coeffs s hm hn hRows)
  have hExec : execute outerSignsProgram (10 + t) s = some final := by
    rw [execute_add, outerSignsProgram_setup s m n hpc hm hn, Option.bind_some]
    exact he
  refine ⟨10 + t, final, hExec, hh, hi.storedRows, hi.signs, hi.original, hi.tail,
    hi.dimension, hi.counter, hi.limit, ?_, outerRows_score_nondecreasing m rows coeffs n, by omega⟩
  exact execute_keeps_large_indices outerSignsProgram 15 (10 + t) s final outerSignsProgram_index_writes hExec

theorem outerSigns_instruction_bound (m n t : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ht : t ≤ n * (371 * m + 62) + 11) : t ≤ 444 * n * m := by
  have hmn : n ≤ n * m := by nlinarith
  have hone : 1 ≤ n * m := by nlinarith
  nlinarith

theorem outerSigns_in_caller (before after : Program) (stop : Instruction)
    (m n : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℕ → ℂ) (s : MachineState)
    (hpc : s.pc = before.length) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hN : ∀ i < m, (rows i).N ≠ 0)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r)
    (hTable : ∀ j < n, ∀ i < m,
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (coeffs j i).re ∧
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (coeffs j i).im) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (embedProgram before outerSignsProgram after stop) t s = some s' ∧
      (embedProgram before outerSignsProgram after stop)[s'.pc]? = some stop ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) = (outerRows m rows coeffs n i).registers r) ∧
      (∀ j < n, s'.memory (outerSignBase m n + j) = outerSign m rows coeffs j) ∧
      (∀ k, outerCoefficientBase m ≤ k → k < outerSignBase m n → s'.memory k = s.memory k) ∧
      (∀ k, outerSignBase m n + n ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ s'.indices 11 = n ∧ s'.indices 12 = n ∧
      (∀ r, 15 ≤ r → s'.indices r = s.indices r) ∧
      coordinateScoreSum m rows ≤ coordinateScoreSum m (outerRows m rows coeffs n) ∧
      t ≤ n * (371 * m + 62) + 11 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hStored, hSigns, hOriginal, hTail, hDim, hCount, hLimit, hMeta, hGain, ht⟩ :=
    outerSignsProgram_correct m n rows coeffs initial rfl hm hn hN hRows hTable
  have hstart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨t, relocateState before.length final, ?_, ?_, hStored, hSigns,
    hOriginal, hTail, hDim, hCount, hLimit, hMeta, hGain, ht⟩
  · simpa only [hstart] using embedProgram_execute before outerSignsProgram after stop t initial final he
  · exact embedProgram_halt_target before outerSignsProgram after stop final hh

/-! Independent algebraic row recurrence and terminal score bridges. -/

open scoped BigOperators

noncomputable def signFoldRows (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) : ℕ → ℕ → SignScoreRow
  | 0 => rows
  | j + 1 => coordinateChosenRows m (signFoldRows m rows coeffs j) (coeffs j)

noncomputable def signFoldSign (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j : ℕ) : ℝ :=
  coordinateChosenSign m (signFoldRows m rows coeffs j) (coeffs j)

theorem signFold_chosen_eq_advance (m : ℕ) (rows : ℕ → SignScoreRow)
    (c : ℕ → ℂ) (i : ℕ) :
    coordinateChosenRows m rows c i = cacheAdvancedRow (rows i) (c i)
      (coordinateChosenSign m rows c) := by
  unfold coordinateChosenRows coordinateChosenSign coordinatePlusRows coordinateMinusRows
  split <;> rfl

theorem signFold_chosen_sign_cases (m : ℕ) (rows : ℕ → SignScoreRow)
    (c : ℕ → ℂ) : coordinateChosenSign m rows c = 1 ∨ coordinateChosenSign m rows c = -1 := by
  unfold coordinateChosenSign
  split <;> simp

theorem signFoldRows_succ_eq_advance (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j i : ℕ) :
    signFoldRows m rows coeffs (j + 1) i =
      cacheAdvancedRow (signFoldRows m rows coeffs j i) (coeffs j i)
        (signFoldSign m rows coeffs j) := by
  exact signFold_chosen_eq_advance m (signFoldRows m rows coeffs j) (coeffs j) i

theorem signFoldRows_N (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j i : ℕ) :
    (signFoldRows m rows coeffs j i).N = (rows i).N := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [signFoldRows_succ_eq_advance]
    exact ih

theorem signFoldRows_weight (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j i : ℕ) :
    (signFoldRows m rows coeffs j i).weight = (rows i).weight := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [signFoldRows_succ_eq_advance]
    exact ih

theorem signFoldRows_normalizers_nonzero (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j : ℕ) (hN : ∀ i < m, (rows i).N ≠ 0) :
    ∀ i < m, (signFoldRows m rows coeffs j i).N ≠ 0 := by
  intro i hi
  rw [signFoldRows_N]
  exact hN i hi

theorem signFoldSign_cases (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j : ℕ) :
    signFoldSign m rows coeffs j = 1 ∨ signFoldSign m rows coeffs j = -1 :=
  signFold_chosen_sign_cases m (signFoldRows m rows coeffs j) (coeffs j)

theorem signFoldSign_sq (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j : ℕ) : (signFoldSign m rows coeffs j) ^ 2 = 1 := by
  rcases signFoldSign_cases m rows coeffs j with h | h <;> simp [h]

theorem signFoldRows_z (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j i : ℕ) :
    (signFoldRows m rows coeffs j i).z = (rows i).z +
      ∑ k ∈ Finset.range j, (signFoldSign m rows coeffs k : ℂ) * coeffs k i := by
  induction j with
  | zero => simp [signFoldRows]
  | succ j ih =>
    rw [signFoldRows_succ_eq_advance]
    change (signFoldRows m rows coeffs j i).z +
      (signFoldSign m rows coeffs j : ℂ) * coeffs j i = _
    rw [ih, Finset.sum_range_succ]
    ring

theorem signFoldRows_S (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j i : ℕ) :
    (signFoldRows m rows coeffs j i).S = (rows i).S -
      ∑ k ∈ Finset.range j, Complex.normSq (coeffs k i) := by
  induction j with
  | zero => simp [signFoldRows]
  | succ j ih =>
    rw [signFoldRows_succ_eq_advance]
    change (signFoldRows m rows coeffs j i).S - Complex.normSq (coeffs j i) = _
    rw [ih, Finset.sum_range_succ]
    ring

theorem signFoldRows_T (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j i : ℕ) :
    (signFoldRows m rows coeffs j i).T = (rows i).T -
      ∑ k ∈ Finset.range j, (coeffs k i) ^ 2 := by
  induction j with
  | zero => simp [signFoldRows]
  | succ j ih =>
    rw [signFoldRows_succ_eq_advance]
    change (signFoldRows m rows coeffs j i).T - (coeffs j i) ^ 2 = _
    rw [ih, Finset.sum_range_succ]
    ring

theorem signFoldRows_U (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j i : ℕ) :
    (signFoldRows m rows coeffs j i).U = (rows i).U -
      ∑ k ∈ Finset.range j, (Complex.normSq (coeffs k i)) ^ 2 := by
  induction j with
  | zero => simp [signFoldRows]
  | succ j ih =>
    rw [signFoldRows_succ_eq_advance]
    change (signFoldRows m rows coeffs j i).U - (Complex.normSq (coeffs j i)) ^ 2 = _
    rw [ih, Finset.sum_range_succ]
    ring

theorem signFoldRows_score_step (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j : ℕ) :
    coordinateScoreSum m (signFoldRows m rows coeffs j) ≤
      coordinateScoreSum m (signFoldRows m rows coeffs (j + 1)) :=
  coordinateChosenRows_nondecreasing m (signFoldRows m rows coeffs j) (coeffs j)

theorem signFoldRows_score_monotone (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) :
    Monotone (fun j => coordinateScoreSum m (signFoldRows m rows coeffs j)) := by
  exact monotone_nat_of_le_succ (fun j => signFoldRows_score_step m rows coeffs j)

theorem signFoldRows_score_initial_le (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j : ℕ) :
    coordinateScoreSum m rows ≤ coordinateScoreSum m (signFoldRows m rows coeffs j) := by
  exact signFoldRows_score_monotone m rows coeffs (Nat.zero_le j)

theorem signFoldSign_empty (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℕ → ℂ) (j : ℕ) :
    signFoldSign 0 rows coeffs j = 1 := by
  simp [signFoldSign, coordinateChosenSign, coordinateScoreSum]

noncomputable def signFoldCache (m : ℕ) (rows : ℕ → SignScoreRow) : SignMomentCache m where
  z := fun i => (rows i).z
  S := fun i => (rows i).S
  T := fun i => (rows i).T
  U := fun i => (rows i).U



theorem signFold_score_as_cachePotential (m : ℕ) (rows : ℕ → SignScoreRow) :
    coordinateScoreSum m rows = signMomentCachePotential
      (fun i => (rows i).weight) (fun i => (rows i).N) (signFoldCache m rows) := by
  simp only [coordinateScoreSum, SignScoreRow.score, signMomentCachePotential, signFoldCache]
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

theorem signFold_score_as_fixed_cachePotential (m : ℕ) (rows : ℕ → SignScoreRow)
    (γ N : Fin m → ℝ) (hγ : ∀ i : Fin m, (rows i).weight = γ i)
    (hN : ∀ i : Fin m, (rows i).N = N i) :
    coordinateScoreSum m rows = signMomentCachePotential γ N (signFoldCache m rows) := by
  rw [signFold_score_as_cachePotential]
  unfold signMomentCachePotential
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [hγ i, hN i]

theorem signFoldRows_score_as_initial_cachePotential (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j : ℕ) :
    coordinateScoreSum m (signFoldRows m rows coeffs j) = signMomentCachePotential
      (fun i => (rows i).weight) (fun i => (rows i).N)
      (signFoldCache m (signFoldRows m rows coeffs j)) := by
  apply signFold_score_as_fixed_cachePotential
  · intro i; exact signFoldRows_weight m rows coeffs j i
  · intro i; exact signFoldRows_N m rows coeffs j i

theorem signFoldCache_plus (m : ℕ) (rows : ℕ → SignScoreRow) (c : ℕ → ℂ) :
    signFoldCache m (coordinatePlusRows rows c) =
      signMomentCacheAdvance (signFoldCache m rows) (fun i => c i) true := by
  simp [signFoldCache, coordinatePlusRows, cacheAdvancedRow, signMomentCacheAdvance]

theorem signFoldCache_minus (m : ℕ) (rows : ℕ → SignScoreRow) (c : ℕ → ℂ) :
    signFoldCache m (coordinateMinusRows rows c) =
      signMomentCacheAdvance (signFoldCache m rows) (fun i => c i) false := by
  simp [signFoldCache, coordinateMinusRows, cacheAdvancedRow, signMomentCacheAdvance,
    sub_eq_add_neg]

theorem signFold_score_plus (m : ℕ) (rows : ℕ → SignScoreRow) (c : ℕ → ℂ) :
    coordinateScoreSum m (coordinatePlusRows rows c) = signMomentCachePotential
      (fun i => (rows i).weight) (fun i => (rows i).N)
      (signMomentCacheAdvance (signFoldCache m rows) (fun i => c i) true) := by
  rw [← signFoldCache_plus]
  apply signFold_score_as_fixed_cachePotential <;> intro i <;> rfl

theorem signFold_score_minus (m : ℕ) (rows : ℕ → SignScoreRow) (c : ℕ → ℂ) :
    coordinateScoreSum m (coordinateMinusRows rows c) = signMomentCachePotential
      (fun i => (rows i).weight) (fun i => (rows i).N)
      (signMomentCacheAdvance (signFoldCache m rows) (fun i => c i) false) := by
  rw [← signFoldCache_minus]
  apply signFold_score_as_fixed_cachePotential <;> intro i <;> rfl

/-- One row decision agrees exactly with the existing cache selector, including its tie rule. -/
theorem signFoldCache_chosen_refines (m : ℕ) (rows : ℕ → SignScoreRow) (c : ℕ → ℂ) :
    signFoldCache m (coordinateChosenRows m rows c) =
      (cachedSignSelect (fun i => (rows i).weight) (fun i => (rows i).N)
        (signFoldCache m rows) [fun i => c i]).2 := by
  by_cases h : coordinateScoreSum m (coordinateMinusRows rows c) ≤
      coordinateScoreSum m (coordinatePlusRows rows c)
  · have hc : signMomentCachePotential (fun i => (rows i).weight) (fun i => (rows i).N)
        (signMomentCacheAdvance (signFoldCache m rows) (fun i => c i) false) ≤
      signMomentCachePotential (fun i => (rows i).weight) (fun i => (rows i).N)
        (signMomentCacheAdvance (signFoldCache m rows) (fun i => c i) true) := by
      rw [← signFold_score_minus, ← signFold_score_plus]
      exact h
    simpa [coordinateChosenRows, h, cachedSignSelect, hc] using signFoldCache_plus m rows c
  · have hc : ¬ signMomentCachePotential (fun i => (rows i).weight) (fun i => (rows i).N)
        (signMomentCacheAdvance (signFoldCache m rows) (fun i => c i) false) ≤
      signMomentCachePotential (fun i => (rows i).weight) (fun i => (rows i).N)
        (signMomentCacheAdvance (signFoldCache m rows) (fun i => c i) true) := by
      rw [← signFold_score_minus, ← signFold_score_plus]
      exact h
    simpa [coordinateChosenRows, h, cachedSignSelect, hc] using signFoldCache_minus m rows c

theorem signFoldRows_cachePotential_monotone (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) :
    Monotone (fun j => signMomentCachePotential (fun i => (rows i).weight)
      (fun i => (rows i).N) (signFoldCache m (signFoldRows m rows coeffs j))) := by
  intro a b hab
  dsimp only
  rw [← signFoldRows_score_as_initial_cachePotential, ← signFoldRows_score_as_initial_cachePotential]
  exact signFoldRows_score_monotone m rows coeffs hab

theorem signFoldRows_terminal_moments (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (n i : ℕ)
    (hS : (rows i).S = ∑ k ∈ Finset.range n, Complex.normSq (coeffs k i))
    (hT : (rows i).T = ∑ k ∈ Finset.range n, (coeffs k i) ^ 2)
    (hU : (rows i).U = ∑ k ∈ Finset.range n, (Complex.normSq (coeffs k i)) ^ 2) :
    (signFoldRows m rows coeffs n i).S = 0 ∧
      (signFoldRows m rows coeffs n i).T = 0 ∧ (signFoldRows m rows coeffs n i).U = 0 := by
  rw [signFoldRows_S, signFoldRows_T, signFoldRows_U, hS, hT, hU]
  simp

theorem signFoldRows_terminal_score (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (n : ℕ)
    (hS : ∀ i < m, (rows i).S = ∑ k ∈ Finset.range n, Complex.normSq (coeffs k i))
    (hT : ∀ i < m, (rows i).T = ∑ k ∈ Finset.range n, (coeffs k i) ^ 2)
    (hU : ∀ i < m, (rows i).U = ∑ k ∈ Finset.range n, (Complex.normSq (coeffs k i)) ^ 2) :
    coordinateScoreSum m (signFoldRows m rows coeffs n) =
      ∑ i ∈ Finset.range m, (rows i).weight * signScorePolynomial
        (Complex.normSq ((rows i).z +
          ∑ k ∈ Finset.range n, (signFoldSign m rows coeffs k : ℂ) * coeffs k i) / (rows i).N) := by
  unfold coordinateScoreSum
  apply Finset.sum_congr rfl
  intro i hi
  rcases signFoldRows_terminal_moments m rows coeffs n i
    (hS i (Finset.mem_range.mp hi)) (hT i (Finset.mem_range.mp hi))
    (hU i (Finset.mem_range.mp hi)) with ⟨hS0, hT0, hU0⟩
  simp only [SignScoreRow.score, hS0, hT0, hU0, signFoldRows_N, signFoldRows_weight,
    signScore_terminal, signFoldRows_z]

theorem signFoldRows_initial_le_terminal_score (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (n : ℕ)
    (hS : ∀ i < m, (rows i).S = ∑ k ∈ Finset.range n, Complex.normSq (coeffs k i))
    (hT : ∀ i < m, (rows i).T = ∑ k ∈ Finset.range n, (coeffs k i) ^ 2)
    (hU : ∀ i < m, (rows i).U = ∑ k ∈ Finset.range n, (Complex.normSq (coeffs k i)) ^ 2) :
    coordinateScoreSum m rows ≤
      ∑ i ∈ Finset.range m, (rows i).weight * signScorePolynomial
        (Complex.normSq ((rows i).z +
          ∑ k ∈ Finset.range n, (signFoldSign m rows coeffs k : ℂ) * coeffs k i) / (rows i).N) := by
  rw [← signFoldRows_terminal_score m rows coeffs n hS hT hU]
  exact signFoldRows_score_initial_le m rows coeffs n

/-! Generic stored row and population assignments with zeroing and finalization. -/

/-- Successful pure row assignments, including the full caller-register frame. -/
def RowAssignmentEffect (assignments : List (ℕ × FieldExpr))
    (transform : SignScoreRow → SignScoreRow) : Prop :=
  ∀ (row : SignScoreRow) (env : ℕ → ℝ), (∀ r < 8, env r = row.registers r) →
    ∃ outEnv : ℕ → ℝ, fieldAssignmentsValue assignments env = some outEnv ∧
      (∀ r < 8, outEnv r = (transform row).registers r) ∧
      (∀ r, 8 ≤ r → outEnv r = env r)

def assignmentRowPrefix (assignments : List (ℕ × FieldExpr)) : Program :=
  loadRowInstructions 0 ++ fieldAssignmentsCompile assignments 16 32 ++
    [.indexSub 3 3 4 (17 + fieldAssignmentsWork assignments)]

def assignmentRowProgram (assignments : List (ℕ × FieldExpr)) : Program :=
  assignmentRowPrefix assignments ++ storeRowInstructions (17 + fieldAssignmentsWork assignments) ++ [.halt]

theorem assignmentRowProgram_length (assignments : List (ℕ × FieldExpr)) :
    (assignmentRowProgram assignments).length = fieldAssignmentsWork assignments + 34 := by
  simp [assignmentRowProgram, assignmentRowPrefix, loadRowInstructions, storeRowInstructions,
    fieldAssignmentsCompile_length]

theorem assignmentRowProgram_store_at (assignments : List (ℕ × FieldExpr)) (j : ℕ) (hj : j < 16) :
    (assignmentRowProgram assignments)[17 + fieldAssignmentsWork assignments + j]? =
      (storeRowInstructions (17 + fieldAssignmentsWork assignments))[j]? := by
  have hlen : (assignmentRowPrefix assignments).length = 17 + fieldAssignmentsWork assignments := by
    simp [assignmentRowPrefix, loadRowInstructions, fieldAssignmentsCompile_length]
    omega
  unfold assignmentRowProgram
  rw [List.append_assoc, List.getElem?_append_right (by rw [hlen]; omega), hlen]
  simp only [Nat.add_sub_cancel_left]
  exact List.getElem?_append_left (by simpa only [storeRowInstructions, List.length_cons, List.length_nil] using hj)

theorem assignmentRowProgram_load_update (assignments : List (ℕ × FieldExpr))
    (transform : SignScoreRow → SignScoreRow) (hBound : fieldAssignmentsBound assignments ≤ 32)
    (hEffect : RowAssignmentEffect assignments transform)
    (s : MachineState) (row : SignScoreRow) (hpc : s.pc = 0) (h1 : s.indices 2 = 1)
    (hmem : ∀ j < 8, s.memory (s.indices 3 + j) = row.registers j) :
    ∃ updated : MachineState,
      execute (assignmentRowProgram assignments) (16 + fieldAssignmentsWork assignments) s = some updated ∧
      updated.pc = 16 + fieldAssignmentsWork assignments ∧
      (∀ j < 8, updated.registers j = (transform row).registers j) ∧
      (∀ j, 8 ≤ j → j < 32 → updated.registers j = s.registers j) ∧
      updated.indices = Function.update s.indices 3 (s.indices 3 + 8) ∧ updated.memory = s.memory := by
  have hread : ∀ j < 8, (assignmentRowProgram assignments)[0 + 2 * j]? =
      some (.read j 3 (0 + 2 * j + 1)) := by
    intro j hj
    interval_cases j <;> rfl
  have haddress : ∀ j < 8, (assignmentRowProgram assignments)[0 + 2 * j + 1]? =
      some (.indexAdd 3 3 2 (0 + 2 * (j + 1))) := by
    intro j hj
    interval_cases j <;> rfl
  have hzero : loadRowPartial s 0 0 = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = 0 at hpc
      subst pc
      simp [loadRowPartial]
  let loaded := loadRowPartial s 0 8
  have heLoad : execute (assignmentRowProgram assignments) 16 s = some loaded := by
    simpa only [hzero] using loadRowPartial_execution (assignmentRowProgram assignments) s 0 8 h1 hread haddress
  have hLoaded : ∀ r < 8, loaded.registers r = row.registers r := by
    intro r hr
    simpa [loaded, loadRowPartial, hr] using hmem r hr
  obtain ⟨outEnv, hValue, hRow, hFrame⟩ := hEffect row loaded.registers hLoaded
  obtain ⟨updated, heUpdate, hpUpdate, hRegisters, hiUpdate, hmUpdate⟩ :=
    fieldAssignments_correct assignments (loadRowInstructions 0)
      ([.indexSub 3 3 4 (17 + fieldAssignmentsWork assignments)] ++
        storeRowInstructions (17 + fieldAssignmentsWork assignments) ++ [.halt])
      32 loaded loaded.registers outEnv rfl hBound (fun _ _ => rfl) hValue
  have heUpdate' : execute (assignmentRowProgram assignments) (fieldAssignmentsWork assignments) loaded =
      some updated := by
    simpa only [assignmentRowProgram, assignmentRowPrefix,
      show (loadRowInstructions 0).length = 16 by rfl, List.append_assoc] using heUpdate
  refine ⟨updated, ?_, hpUpdate, ?_, ?_, hiUpdate, hmUpdate⟩
  · rw [execute_add, heLoad, Option.bind_some]
    exact heUpdate'
  · intro r hr
    exact (hRegisters r (by omega)).trans (hRow r hr)
  · intro r hr h32
    simpa [loaded, loadRowPartial, show ¬ r < 8 by omega] using (hRegisters r h32).trans (hFrame r hr)

/-- Generic stored-row transformation. All loads, compiler instructions, rewind,
writes and address increments are executed and charged. -/
theorem assignmentRowProgram_correct (assignments : List (ℕ × FieldExpr))
    (transform : SignScoreRow → SignScoreRow) (hBound : fieldAssignmentsBound assignments ≤ 32)
    (hEffect : RowAssignmentEffect assignments transform)
    (s : MachineState) (row : SignScoreRow) (hpc : s.pc = 0) (h1 : s.indices 2 = 1) (h8 : s.indices 4 = 8)
    (hmem : ∀ j < 8, s.memory (s.indices 3 + j) = row.registers j) :
    ∃ s' : MachineState,
      execute (assignmentRowProgram assignments) (fieldAssignmentsWork assignments + 33) s = some s' ∧
      Halted (assignmentRowProgram assignments) s' ∧
      (∀ j < 8, s'.memory (s.indices 3 + j) = (transform row).registers j) ∧
      (∀ k, k < s.indices 3 ∨ s.indices 3 + 8 ≤ k → s'.memory k = s.memory k) ∧
      (∀ j, 8 ≤ j → j < 32 → s'.registers j = s.registers j) ∧
      s'.indices 3 = s.indices 3 + 8 ∧ (∀ j, j ≠ 3 → s'.indices j = s.indices j) := by
  obtain ⟨updated, heFirst, hpUpdated, hRow, hFrame, hiUpdate, hmUpdate⟩ :=
    assignmentRowProgram_load_update assignments transform hBound hEffect s row hpc h1 hmem
  have hidx3 : updated.indices 3 = s.indices 3 + 8 := by simp [hiUpdate]
  have hidx2 : updated.indices 2 = 1 := by simpa [hiUpdate] using h1
  have hidx4 : updated.indices 4 = 8 := by simpa [hiUpdate] using h8
  have hReset : (assignmentRowProgram assignments)[16 + fieldAssignmentsWork assignments]? =
      some (.indexSub 3 3 4 (17 + fieldAssignmentsWork assignments)) := by
    have hlen : (loadRowInstructions 0 ++ fieldAssignmentsCompile assignments 16 32).length =
        16 + fieldAssignmentsWork assignments := by
      simp [loadRowInstructions, fieldAssignmentsCompile_length]
      omega
    simpa only [assignmentRowProgram, assignmentRowPrefix, ← hlen,
      List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using instruction_at_prefix
        (loadRowInstructions 0 ++ fieldAssignmentsCompile assignments 16 32)
        (storeRowInstructions (17 + fieldAssignmentsWork assignments) ++ [.halt])
        (.indexSub 3 3 4 (17 + fieldAssignmentsWork assignments))
  let rewound : MachineState := {updated with
    pc := 17 + fieldAssignmentsWork assignments
    indices := Function.update updated.indices 3 (s.indices 3)}
  have heReset : execute (assignmentRowProgram assignments) 1 updated = some rewound := by
    simp [execute, step, hpUpdated, hReset, hidx3, hidx4, rewound]
  have hWrite : ∀ j < 8, (assignmentRowProgram assignments)[17 + fieldAssignmentsWork assignments + 2 * j]? =
      some (.write 3 j (17 + fieldAssignmentsWork assignments + 2 * j + 1)) := by
    intro j hj
    rw [assignmentRowProgram_store_at _ _ (by omega)]
    interval_cases j <;> rfl
  have hStoreAddress : ∀ j < 8,
      (assignmentRowProgram assignments)[17 + fieldAssignmentsWork assignments + 2 * j + 1]? =
        some (.indexAdd 3 3 2 (17 + fieldAssignmentsWork assignments + 2 * (j + 1))) := by
    intro j hj
    rw [show 17 + fieldAssignmentsWork assignments + 2 * j + 1 =
      17 + fieldAssignmentsWork assignments + (2 * j + 1) by omega,
      assignmentRowProgram_store_at _ _ (by omega)]
    interval_cases j <;> simp [storeRowInstructions]
  have hStoreZero : storeRowPartial rewound (17 + fieldAssignmentsWork assignments) 0 = rewound := by
    simp [storeRowPartial, rewound, memoryBlockWrite_zero]
  let final := storeRowPartial rewound (17 + fieldAssignmentsWork assignments) 8
  have heStore : execute (assignmentRowProgram assignments) 16 rewound = some final := by
    simpa only [hStoreZero] using storeRowPartial_execution (assignmentRowProgram assignments) rewound
      (17 + fieldAssignmentsWork assignments) 8 (by simpa [rewound] using hidx2) hWrite hStoreAddress
  have heSecond : execute (assignmentRowProgram assignments) (16 + fieldAssignmentsWork assignments + 1) s =
      some rewound := coordinateExecute_trans _ _ _ _ _ _ heFirst heReset
  have heAll : execute (assignmentRowProgram assignments) (fieldAssignmentsWork assignments + 33) s = some final := by
    rw [show fieldAssignmentsWork assignments + 33 = (16 + fieldAssignmentsWork assignments + 1) + 16 by omega]
    exact coordinateExecute_trans _ _ _ _ _ _ heSecond heStore
  have hmOriginal : rewound.memory = s.memory := hmUpdate
  have hHalt : Halted (assignmentRowProgram assignments) final := by
    have hlen : (assignmentRowPrefix assignments ++ storeRowInstructions (17 + fieldAssignmentsWork assignments)).length =
        17 + fieldAssignmentsWork assignments + 16 := by
      simp [assignmentRowPrefix, loadRowInstructions, storeRowInstructions, fieldAssignmentsCompile_length]
      omega
    unfold Halted
    change (assignmentRowProgram assignments)[17 + fieldAssignmentsWork assignments + 2 * 8]? = some .halt
    rw [show 17 + fieldAssignmentsWork assignments + 2 * 8 =
      (assignmentRowPrefix assignments ++ storeRowInstructions (17 + fieldAssignmentsWork assignments)).length by omega]
    exact instruction_at_prefix _ [] .halt
  refine ⟨final, heAll, hHalt, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have h := memoryBlockWrite_inside rewound.memory (rewound.indices 3) 8 rewound.registers j hj
    simpa [final, storeRowPartial, rewound, hRow j hj] using h
  · intro k hk
    have h := memoryBlockWrite_outside rewound.memory (rewound.indices 3) 8 rewound.registers k
      (by simpa [rewound] using hk)
    simpa only [final, storeRowPartial, hmOriginal] using h
  · intro j hj h32
    simpa [final, storeRowPartial, rewound] using hFrame j hj h32
  · simp [final, storeRowPartial, rewound]
  · intro j hj
    simp [final, storeRowPartial, rewound, hj, hiUpdate]

theorem assignmentRow_in_caller (before after : Program) (stop : Instruction)
    (assignments : List (ℕ × FieldExpr)) (transform : SignScoreRow → SignScoreRow)
    (hBound : fieldAssignmentsBound assignments ≤ 32) (hEffect : RowAssignmentEffect assignments transform)
    (s : MachineState) (row : SignScoreRow) (hpc : s.pc = before.length)
    (h1 : s.indices 2 = 1) (h8 : s.indices 4 = 8)
    (hmem : ∀ j < 8, s.memory (s.indices 3 + j) = row.registers j) :
    ∃ s' : MachineState,
      execute (embedProgram before (assignmentRowProgram assignments) after stop)
        (fieldAssignmentsWork assignments + 33) s = some s' ∧
      (embedProgram before (assignmentRowProgram assignments) after stop)[s'.pc]? = some stop ∧
      (∀ j < 8, s'.memory (s.indices 3 + j) = (transform row).registers j) ∧
      (∀ k, k < s.indices 3 ∨ s.indices 3 + 8 ≤ k → s'.memory k = s.memory k) ∧
      (∀ j, 8 ≤ j → j < 32 → s'.registers j = s.registers j) ∧
      s'.indices 3 = s.indices 3 + 8 ∧ (∀ j, j ≠ 3 → s'.indices j = s.indices j) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨final, he, hh, hStored, hOutside, hFrame, hPointer, hIndices⟩ :=
    assignmentRowProgram_correct assignments transform hBound hEffect initial row rfl h1 h8 hmem
  have hstart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨relocateState before.length final, ?_, ?_, hStored, hOutside, hFrame, hPointer, hIndices⟩
  · simpa only [hstart] using embedProgram_execute before (assignmentRowProgram assignments) after stop
      (fieldAssignmentsWork assignments + 33) initial final he
  · exact embedProgram_halt_target before (assignmentRowProgram assignments) after stop final hh

noncomputable def zeroCacheRow (row : SignScoreRow) : SignScoreRow where
  z := 0
  S := 0
  T := 0
  U := 0
  N := 0
  weight := row.weight

def zeroCacheAssignments : List (ℕ × FieldExpr) :=
  [(0, .lit 0), (1, .lit 0), (2, .lit 0), (3, .lit 0), (4, .lit 0), (5, .lit 0), (6, .lit 0)]

theorem zeroCacheAssignments_work : fieldAssignmentsWork zeroCacheAssignments = 14 := by rfl

theorem zeroCacheAssignments_bound : fieldAssignmentsBound zeroCacheAssignments = 7 := by rfl

theorem zeroCacheAssignments_effect : RowAssignmentEffect zeroCacheAssignments zeroCacheRow := by
  intro row env hin
  let outEnv := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update env 0 0) 1 0) 2 0) 3 0) 4 0) 5 0) 6 0
  refine ⟨outEnv, ?_, ?_, ?_⟩
  · simp [zeroCacheAssignments, fieldAssignmentsValue, FieldExpr.value, outEnv]
  · intro r hr
    interval_cases r <;>
      simp [outEnv, zeroCacheRow, SignScoreRow.registers, scalarSignScoreRegisters, hin 7 (by omega)]
  · intro r hr
    simp [outEnv, Function.update_of_ne, show r ≠ 0 by omega, show r ≠ 1 by omega,
      show r ≠ 2 by omega, show r ≠ 3 by omega, show r ≠ 4 by omega,
      show r ≠ 5 by omega, show r ≠ 6 by omega]

/-- Turn the negative moment accumulators into the initial positive moments;
the original normalizer is set equal to the completed energy. -/
noncomputable def finishCacheRow (row : SignScoreRow) : SignScoreRow where
  z := row.z
  S := -row.S
  T := -row.T
  U := -row.U
  N := -row.S
  weight := row.weight

def finishCacheAssignments : List (ℕ × FieldExpr) :=
  [(2, .binary .sub (.lit 0) (.reg 2)),
   (3, .binary .sub (.lit 0) (.reg 3)),
   (4, .binary .sub (.lit 0) (.reg 4)),
   (5, .binary .sub (.lit 0) (.reg 5)),
   (6, .reg 2)]

theorem finishCacheAssignments_work : fieldAssignmentsWork finishCacheAssignments = 18 := by rfl

theorem finishCacheAssignments_bound : fieldAssignmentsBound finishCacheAssignments = 7 := by rfl

theorem finishCacheAssignments_effect : RowAssignmentEffect finishCacheAssignments finishCacheRow := by
  intro row env hin
  let outEnv := Function.update (Function.update (Function.update (Function.update
    (Function.update env 2 (-env 2)) 3 (-env 3)) 4 (-env 4)) 5 (-env 5)) 6 (-env 2)
  refine ⟨outEnv, ?_, ?_, ?_⟩
  · simp [finishCacheAssignments, fieldAssignmentsValue, FieldExpr.value, fieldOpValue, outEnv]
  · intro r hr
    interval_cases r <;>
      simp [outEnv, finishCacheRow, SignScoreRow.registers, scalarSignScoreRegisters,
        hin 0 (by omega), hin 1 (by omega), hin 2 (by omega), hin 3 (by omega),
        hin 4 (by omega), hin 5 (by omega), hin 7 (by omega)]
  · intro r hr
    simp [outEnv, Function.update_of_ne, show r ≠ 2 by omega, show r ≠ 3 by omega,
      show r ≠ 4 by omega, show r ≠ 5 by omega, show r ≠ 6 by omega]

def assignmentPopulationPrefix (assignments : List (ℕ × FieldExpr)) : Program := [
  .indexLiteral 1 0 1,
  .indexLiteral 2 1 2,
  .indexLiteral 4 8 3,
  .indexLiteral 3 0 4,
  .indexBranchLT 1 0 5 (fieldAssignmentsWork assignments + 39)]

def assignmentPopulationProgram (assignments : List (ℕ × FieldExpr)) : Program :=
  embedProgram (assignmentPopulationPrefix assignments) (assignmentRowProgram assignments)
    [.halt] (.indexAdd 1 1 2 4)

theorem assignmentPopulationProgram_length (assignments : List (ℕ × FieldExpr)) :
    (assignmentPopulationProgram assignments).length = fieldAssignmentsWork assignments + 40 := by
  simp [assignmentPopulationProgram, embedProgram, assignmentPopulationPrefix, assignmentRowProgram_length]

theorem assignmentPopulationProgram_prefix (assignments : List (ℕ × FieldExpr)) (j : ℕ) (hj : j < 5) :
    (assignmentPopulationProgram assignments)[j]? = (assignmentPopulationPrefix assignments)[j]? := by
  unfold assignmentPopulationProgram embedProgram
  rw [List.append_assoc]
  exact List.getElem?_append_left (by simpa [assignmentPopulationPrefix] using hj)

noncomputable def assignmentPopulationInvariant (m : ℕ) (rows : ℕ → SignScoreRow)
    (transform : SignScoreRow → SignScoreRow) (memory : ℕ → ℝ) (indices : ℕ → ℕ)
    (j : ℕ) (s : MachineState) : Prop :=
  s.indices 3 = 8 * j ∧ s.indices 4 = 8 ∧
    (∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (if i < j then transform (rows i) else rows i).registers r) ∧
    (∀ k, 8 * m ≤ k → s.memory k = memory k) ∧
    (∀ r, 5 ≤ r → s.indices r = indices r)

theorem assignmentPopulationProgram_loop (assignments : List (ℕ × FieldExpr))
    (transform : SignScoreRow → SignScoreRow) (hBound : fieldAssignmentsBound assignments ≤ 32)
    (hEffect : RowAssignmentEffect assignments transform)
    (m : ℕ) (rows : ℕ → SignScoreRow) (memory : ℕ → ℝ) (indices : ℕ → ℕ)
    (s : MachineState) (hpc : s.pc = 4) (hzero : s.indices 1 = 0)
    (hm : s.indices 0 = m) (h1 : s.indices 2 = 1)
    (hInv : assignmentPopulationInvariant m rows transform memory indices 0 s) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (assignmentPopulationProgram assignments) t s = some s' ∧ Halted (assignmentPopulationProgram assignments) s' ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) = (transform (rows i)).registers r) ∧
      (∀ k, 8 * m ≤ k → s'.memory k = memory k) ∧
      s'.indices 0 = m ∧ (∀ r, 5 ≤ r → s'.indices r = indices r) ∧
      t ≤ m * (fieldAssignmentsWork assignments + 35) + 1 := by
  have hguard : (assignmentPopulationProgram assignments)[4]? =
      some (.indexBranchLT 1 0 5 (fieldAssignmentsWork assignments + 39)) :=
    assignmentPopulationProgram_prefix assignments 4 (by omega)
  have hbody : ∀ (j : ℕ) (a : MachineState), j < m → a.pc = 4 →
      a.indices 1 = j → a.indices 0 = m → a.indices 2 = 1 →
      assignmentPopulationInvariant m rows transform memory indices j a →
      ∃ (t : ℕ) (b : MachineState),
        execute (assignmentPopulationProgram assignments) t {a with pc := 5} = some b ∧
        t ≤ fieldAssignmentsWork assignments + 33 ∧
        (assignmentPopulationProgram assignments)[b.pc]? = some (.indexAdd 1 1 2 4) ∧
        b.indices 1 = j ∧ b.indices 0 = m ∧ b.indices 2 = 1 ∧
        assignmentPopulationInvariant m rows transform memory indices (j + 1) (countedLoopBump b 1 2 4) := by
    intro j a hj _ hCounter hDim hOne hi
    rcases hi with ⟨hPointer, hEight, hRows, hTail, hMeta⟩
    have hCurrent : ∀ r < 8, a.memory (a.indices 3 + r) = (rows j).registers r := by
      intro r hr
      simpa [hPointer] using hRows j hj r hr
    obtain ⟨b, he, hat, hStored, hOutside, hRegs, hNextPointer, hIndices⟩ :=
      assignmentRow_in_caller (assignmentPopulationPrefix assignments) [.halt] (.indexAdd 1 1 2 4)
        assignments transform hBound hEffect {a with pc := 5} (rows j) rfl hOne hEight hCurrent
    refine ⟨fieldAssignmentsWork assignments + 33, b, he, le_rfl, hat,
      (hIndices 1 (by omega)).trans hCounter, (hIndices 0 (by omega)).trans hDim,
      (hIndices 2 (by omega)).trans hOne, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [countedLoopBump, hPointer, Nat.mul_add] using hNextPointer
    · simpa [countedLoopBump] using (hIndices 4 (by omega)).trans hEight
    · intro i hi r hr
      by_cases hij : i = j
      · subst i
        simpa [countedLoopBump, hPointer] using hStored r hr
      · have hout : 8 * i + r < a.indices 3 ∨ a.indices 3 + 8 ≤ 8 * i + r := by
          rw [hPointer]
          omega
        change b.memory (8 * i + r) = _
        rw [hOutside _ hout]
        have hcompare : (i < j + 1) ↔ (i < j) := by omega
        simpa only [hcompare] using hRows i hi r hr
    · intro k hk
      exact (hOutside k (Or.inr (by rw [hPointer]; omega))).trans (hTail k hk)
    · intro r hr
      simpa [countedLoopBump, show r ≠ 1 by omega] using (hIndices r (by omega)).trans (hMeta r hr)
  obtain ⟨t, final, he, hp, hc, hl, ho, hi, ht⟩ := countedLoop_execution_at
    (assignmentPopulationProgram assignments) 1 0 2 4 5 (fieldAssignmentsWork assignments + 39) m
    (fieldAssignmentsWork assignments + 33) (by omega) (by omega) hguard
    (assignmentPopulationInvariant m rows transform memory indices) hbody m 0 s (by omega)
    hpc hzero hm h1 hInv
  rcases hi with ⟨hPointer, hEight, hRows, hTail, hMeta⟩
  refine ⟨t, final, he, ?_, ?_, hTail, hl, hMeta, by omega⟩
  · have hlen : ((assignmentPopulationPrefix assignments) ++
        (assignmentRowProgram assignments).map (relocateInstruction 5 (.indexAdd 1 1 2 4))).length =
        fieldAssignmentsWork assignments + 39 := by
      simp [assignmentPopulationPrefix, assignmentRowProgram_length]
    unfold Halted
    rw [hp, ← hlen]
    exact instruction_at_prefix _ [] .halt
  · intro i hi r hr
    simpa only [hi, ite_true] using hRows i hi r hr

noncomputable def assignmentPopulationReady (s : MachineState) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update (Function.update (Function.update s.indices 1 0) 2 1) 4 8) 3 0}

theorem assignmentPopulationProgram_setup (assignments : List (ℕ × FieldExpr)) (s : MachineState)
    (hpc : s.pc = 0) :
    execute (assignmentPopulationProgram assignments) 4 s = some (assignmentPopulationReady s) := by
  have hp0 := assignmentPopulationProgram_prefix assignments 0 (by omega)
  have hp1 := assignmentPopulationProgram_prefix assignments 1 (by omega)
  have hp2 := assignmentPopulationProgram_prefix assignments 2 (by omega)
  have hp3 := assignmentPopulationProgram_prefix assignments 3 (by omega)
  simp [execute, step, hpc, hp0, hp1, hp2, hp3, assignmentPopulationPrefix, assignmentPopulationReady]

theorem assignmentPopulationProgram_correct (assignments : List (ℕ × FieldExpr))
    (transform : SignScoreRow → SignScoreRow) (hBound : fieldAssignmentsBound assignments ≤ 32)
    (hEffect : RowAssignmentEffect assignments transform)
    (m : ℕ) (rows : ℕ → SignScoreRow) (s : MachineState) (hpc : s.pc = 0) (hm : s.indices 0 = m)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (assignmentPopulationProgram assignments) t s = some s' ∧ Halted (assignmentPopulationProgram assignments) s' ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) = (transform (rows i)).registers r) ∧
      (∀ k, 8 * m ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ (∀ r, 5 ≤ r → s'.indices r = s.indices r) ∧
      t ≤ m * (fieldAssignmentsWork assignments + 35) + 5 := by
  have hInv : assignmentPopulationInvariant m rows transform s.memory s.indices 0 (assignmentPopulationReady s) := by
    refine ⟨by simp [assignmentPopulationReady], by simp [assignmentPopulationReady], ?_, fun _ _ => rfl, ?_⟩
    · simpa only [assignmentPopulationReady, Nat.not_lt_zero, ite_false] using hRows
    · intro r hr
      simp [assignmentPopulationReady, show r ≠ 1 by omega, show r ≠ 2 by omega,
        show r ≠ 3 by omega, show r ≠ 4 by omega]
  obtain ⟨t, final, he, hh, hStored, hTail, hDim, hMeta, ht⟩ :=
    assignmentPopulationProgram_loop assignments transform hBound hEffect m rows s.memory s.indices
      (assignmentPopulationReady s) rfl (by simp [assignmentPopulationReady])
      (by simpa [assignmentPopulationReady] using hm) (by simp [assignmentPopulationReady]) hInv
  refine ⟨4 + t, final, ?_, hh, hStored, hTail, hDim, hMeta, by omega⟩
  rw [execute_add, assignmentPopulationProgram_setup assignments s hpc, Option.bind_some]
  exact he

theorem assignmentPopulation_in_caller (before after : Program) (stop : Instruction)
    (assignments : List (ℕ × FieldExpr)) (transform : SignScoreRow → SignScoreRow)
    (hBound : fieldAssignmentsBound assignments ≤ 32) (hEffect : RowAssignmentEffect assignments transform)
    (m : ℕ) (rows : ℕ → SignScoreRow) (s : MachineState) (hpc : s.pc = before.length) (hm : s.indices 0 = m)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (embedProgram before (assignmentPopulationProgram assignments) after stop) t s = some s' ∧
      (embedProgram before (assignmentPopulationProgram assignments) after stop)[s'.pc]? = some stop ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) = (transform (rows i)).registers r) ∧
      (∀ k, 8 * m ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ (∀ r, 5 ≤ r → s'.indices r = s.indices r) ∧
      t ≤ m * (fieldAssignmentsWork assignments + 35) + 5 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hStored, hTail, hDim, hMeta, ht⟩ :=
    assignmentPopulationProgram_correct assignments transform hBound hEffect m rows initial rfl hm hRows
  have hstart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨t, relocateState before.length final, ?_, ?_, hStored, hTail, hDim, hMeta, ht⟩
  · simpa only [hstart] using embedProgram_execute before (assignmentPopulationProgram assignments) after stop t initial final he
  · exact embedProgram_halt_target before (assignmentPopulationProgram assignments) after stop final hh

theorem zeroCachePopulation_in_caller (before after : Program) (stop : Instruction)
    (m : ℕ) (rows : ℕ → SignScoreRow) (s : MachineState) (hpc : s.pc = before.length) (hm : s.indices 0 = m)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (embedProgram before (assignmentPopulationProgram zeroCacheAssignments) after stop) t s = some s' ∧
      (embedProgram before (assignmentPopulationProgram zeroCacheAssignments) after stop)[s'.pc]? = some stop ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) = (zeroCacheRow (rows i)).registers r) ∧
      (∀ k, 8 * m ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ (∀ r, 5 ≤ r → s'.indices r = s.indices r) ∧ t ≤ 49 * m + 5 := by
  simpa only [zeroCacheAssignments_work, show 14 + 35 = 49 by rfl, Nat.mul_comm m 49] using
    assignmentPopulation_in_caller before after stop zeroCacheAssignments zeroCacheRow
      (by rw [zeroCacheAssignments_bound]; omega) zeroCacheAssignments_effect m rows s hpc hm hRows

theorem finishCachePopulation_in_caller (before after : Program) (stop : Instruction)
    (m : ℕ) (rows : ℕ → SignScoreRow) (s : MachineState) (hpc : s.pc = before.length) (hm : s.indices 0 = m)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (embedProgram before (assignmentPopulationProgram finishCacheAssignments) after stop) t s = some s' ∧
      (embedProgram before (assignmentPopulationProgram finishCacheAssignments) after stop)[s'.pc]? = some stop ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) = (finishCacheRow (rows i)).registers r) ∧
      (∀ k, 8 * m ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ (∀ r, 5 ≤ r → s'.indices r = s.indices r) ∧ t ≤ 53 * m + 5 := by
  simpa only [finishCacheAssignments_work, show 18 + 35 = 53 by rfl, Nat.mul_comm m 53] using
    assignmentPopulation_in_caller before after stop finishCacheAssignments finishCacheRow
      (by rw [finishCacheAssignments_bound]; omega) finishCacheAssignments_effect m rows s hpc hm hRows

/-! Normalized retention for the actual recorded outer-loop signs. -/

open scoped BigOperators

structure OuterRetentionData (m n : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) : Prop where
  z_zero : ∀ i < m, (rows i).z = 0
  S_eq : ∀ i < m, (rows i).S = ∑ k ∈ Finset.range n, Complex.normSq (coeffs k i)
  N_eq : ∀ i < m, (rows i).N = ∑ k ∈ Finset.range n, Complex.normSq (coeffs k i)
  T_eq : ∀ i < m, (rows i).T = ∑ k ∈ Finset.range n, (coeffs k i) ^ 2
  U_eq : ∀ i < m, (rows i).U = ∑ k ∈ Finset.range n, (Complex.normSq (coeffs k i)) ^ 2
  N_pos : ∀ i < m, 0 < (rows i).N
  weight_nonneg : ∀ i < m, 0 ≤ (rows i).weight

theorem outerRetention_rows_coherent (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j : ℕ) :
    outerRows m rows coeffs j = signFoldRows m rows coeffs j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change coordinateChosenRows m (outerRows m rows coeffs j) (coeffs j) =
      coordinateChosenRows m (signFoldRows m rows coeffs j) (coeffs j)
    rw [ih]

theorem outerRetention_sign_coherent (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (j : ℕ) :
    outerSign m rows coeffs j = signFoldSign m rows coeffs j := by
  unfold outerSign signFoldSign
  rw [outerRetention_rows_coherent]

theorem outerRetention_square_sum_norm_le (c : ℕ → ℂ) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, (c k) ^ 2‖ ≤ ∑ k ∈ Finset.range n, Complex.normSq (c k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    calc
      _ ≤ ‖∑ k ∈ Finset.range n, (c k) ^ 2‖ + ‖(c n) ^ 2‖ := norm_add_le _ _
      _ ≤ (∑ k ∈ Finset.range n, Complex.normSq (c k)) + Complex.normSq (c n) := by
        apply add_le_add ih
        rw [norm_pow, Complex.normSq_eq_norm_sq]

theorem outerRetention_square_sum_normSq_le (c : ℕ → ℂ) (n : ℕ) :
    Complex.normSq (∑ k ∈ Finset.range n, (c k) ^ 2) ≤
      (∑ k ∈ Finset.range n, Complex.normSq (c k)) ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (outerRetention_square_sum_norm_le c n) 2

theorem outerRetention_zero_score_lower (c : ℕ → ℂ) (n : ℕ)
    (hE : 0 < ∑ k ∈ Finset.range n, Complex.normSq (c k)) :
    (1 / 2 : ℝ) ≤ signScore 0
      (∑ k ∈ Finset.range n, Complex.normSq (c k))
      (∑ k ∈ Finset.range n, (c k) ^ 2)
      (∑ k ∈ Finset.range n, (Complex.normSq (c k)) ^ 2)
      (∑ k ∈ Finset.range n, Complex.normSq (c k)) := by
  apply signScore_zero_lower _ _ _ hE (outerRetention_square_sum_normSq_le c n)
  exact Finset.sum_nonneg (fun k _ => sq_nonneg (Complex.normSq (c k)))

theorem outerRetention_initial_score_lower (m n : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (h : OuterRetentionData m n rows coeffs) :
    (∑ i ∈ Finset.range m, (rows i).weight) / 2 ≤ coordinateScoreSum m rows := by
  calc
    _ = ∑ i ∈ Finset.range m, (rows i).weight * (1 / 2 : ℝ) := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ _ := by
      unfold coordinateScoreSum
      apply Finset.sum_le_sum
      intro i hi
      have him : i < m := Finset.mem_range.mp hi
      apply mul_le_mul_of_nonneg_left _ (h.weight_nonneg i him)
      change (1 / 2 : ℝ) ≤ signScore (rows i).z (rows i).S (rows i).T (rows i).U (rows i).N
      rw [h.z_zero i him, h.S_eq i him, h.T_eq i him, h.U_eq i him, h.N_eq i him]
      apply outerRetention_zero_score_lower
      rw [← h.N_eq i him]
      exact h.N_pos i him

theorem outerRetention_terminal_score (m n : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (h : OuterRetentionData m n rows coeffs) :
    coordinateScoreSum m (outerRows m rows coeffs n) =
      ∑ i ∈ Finset.range m, (rows i).weight * signScorePolynomial
        (Complex.normSq (outerRows m rows coeffs n i).z / (rows i).N) := by
  rw [outerRetention_rows_coherent]
  unfold coordinateScoreSum
  apply Finset.sum_congr rfl
  intro i hi
  have him : i < m := Finset.mem_range.mp hi
  rcases signFoldRows_terminal_moments m rows coeffs n i
    (h.S_eq i him) (h.T_eq i him) (h.U_eq i him) with ⟨hS, hT, hU⟩
  simp only [SignScoreRow.score, hS, hT, hU, signFoldRows_weight, signFoldRows_N, signScore_terminal]

theorem outerRetention_sum_fin_eq_range (m : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin m, f i) = ∑ i ∈ Finset.range m, f i := by
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

theorem outerRetention_polynomial_weight_bound (m : ℕ) (w Z : ℕ → ℝ)
    (hw : ∀ i < m, 0 ≤ w i)
    (hscore : (∑ i ∈ Finset.range m, w i) / 2 ≤
      ∑ i ∈ Finset.range m, w i * signScorePolynomial (Z i)) :
    (∑ i ∈ Finset.range m, w i) / 5 ≤
      ∑ i ∈ Finset.range m, if (1 / 4 : ℝ) ≤ Z i then w i else 0 := by
  have hscoreFin : (∑ i : Fin m, w i) / 2 ≤
      ∑ i : Fin m, w i * signScorePolynomial (Z i) := by
    rw [outerRetention_sum_fin_eq_range m w,
      outerRetention_sum_fin_eq_range m (fun i => w i * signScorePolynomial (Z i))]
    exact hscore
  have h := signScorePolynomial_weight_bound (fun i : Fin m => w i) (fun i : Fin m => Z i)
    (fun i => hw i i.isLt) hscoreFin
  rw [outerRetention_sum_fin_eq_range m w,
    outerRetention_sum_fin_eq_range m (fun i => if (1 / 4 : ℝ) ≤ Z i then w i else 0)] at h
  exact h

theorem outerRetention_threshold_iff (z : ℂ) (N : ℝ) (hN : 0 < N) :
    ((1 / 4 : ℝ) ≤ Complex.normSq z / N) ↔ N ≤ 4 * Complex.normSq z := by
  rw [le_div_iff₀ hN]
  constructor <;> intro h <;> nlinarith

theorem outerRetention_weighted_mass (m n : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (h : OuterRetentionData m n rows coeffs) :
    (∑ i ∈ Finset.range m, (rows i).weight) / 5 ≤
      ∑ i ∈ Finset.range m,
        if (rows i).N ≤ 4 * Complex.normSq (outerRows m rows coeffs n i).z
        then (rows i).weight else 0 := by
  have hscore := (outerRetention_initial_score_lower m n rows coeffs h).trans
    (outerRows_score_nondecreasing m rows coeffs n)
  rw [outerRetention_terminal_score m n rows coeffs h] at hscore
  have hmass := outerRetention_polynomial_weight_bound m (fun i => (rows i).weight)
    (fun i => Complex.normSq (outerRows m rows coeffs n i).z / (rows i).N)
    h.weight_nonneg hscore
  calc
    _ ≤ _ := hmass
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [outerRetention_threshold_iff _ _ (h.N_pos i (Finset.mem_range.mp hi))]

theorem outerRetention_z_signed (m : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (n i : ℕ) (hz : (rows i).z = 0) :
    (outerRows m rows coeffs n i).z =
      ∑ j ∈ Finset.range n, (outerSign m rows coeffs j : ℂ) * coeffs j i := by
  simp only [outerRetention_rows_coherent, signFoldRows_z, hz, zero_add,
    outerRetention_sign_coherent]

/-- The actual real signs recorded by the machine satisfy the normalized 1/5
retention conclusion. Normalized initial data is an assumption, not an initializer. -/
theorem outerRetention_recorded_signs (m n : ℕ) (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) (s : MachineState) (h : OuterRetentionData m n rows coeffs)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r)
    (hTable : ∀ j < n, ∀ i < m,
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (coeffs j i).re ∧
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (coeffs j i).im) :
    ∃ (t : ℕ) (final : MachineState),
      execute outerSignsProgram t s = some final ∧ Halted outerSignsProgram final ∧
      (∀ i < m, ∀ r < 8, final.memory (8 * i + r) = (outerRows m rows coeffs n i).registers r) ∧
      (∀ j < n, final.memory (outerSignBase m n + j) = outerSign m rows coeffs j) ∧
      (∀ j < n, final.memory (outerSignBase m n + j) = 1 ∨
        final.memory (outerSignBase m n + j) = -1) ∧
      (∀ i < m, (outerRows m rows coeffs n i).z =
        ∑ j ∈ Finset.range n, (final.memory (outerSignBase m n + j) : ℂ) * coeffs j i) ∧
      (∑ i ∈ Finset.range m, (rows i).weight) / 5 ≤
        (∑ i ∈ Finset.range m,
          if (rows i).N ≤ 4 * Complex.normSq
            (∑ j ∈ Finset.range n, (final.memory (outerSignBase m n + j) : ℂ) * coeffs j i)
          then (rows i).weight else 0) ∧
      (∀ k, outerCoefficientBase m ≤ k → k < outerSignBase m n → final.memory k = s.memory k) ∧
      (∀ k, outerSignBase m n + n ≤ k → final.memory k = s.memory k) ∧
      (∀ r, 15 ≤ r → final.indices r = s.indices r) ∧ t ≤ n * (371 * m + 62) + 11 := by
  obtain ⟨t, final, he, hh, hFinalRows, hSigns, hOriginal, hTail, hDimension, hCounter,
      hLimit, hMetadata, hGain, hCost⟩ :=
    outerSignsProgram_correct m n rows coeffs s hpc hm hn
      (fun i hi => (h.N_pos i hi).ne') hRows hTable
  have hActualSigns : ∀ j < n, final.memory (outerSignBase m n + j) = 1 ∨
      final.memory (outerSignBase m n + j) = -1 := by
    intro j hj
    rw [hSigns j hj]
    exact outerSign_is_sign m rows coeffs j
  have hSigned : ∀ i < m, (outerRows m rows coeffs n i).z =
      ∑ j ∈ Finset.range n, (final.memory (outerSignBase m n + j) : ℂ) * coeffs j i := by
    intro i hi
    rw [outerRetention_z_signed m rows coeffs n i (h.z_zero i hi)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hSigns j (Finset.mem_range.mp hj)]
  refine ⟨t, final, he, hh, hFinalRows, hSigns, hActualSigns, hSigned, ?_,
    hOriginal, hTail, hMetadata, hCost⟩
  calc
    _ ≤ ∑ i ∈ Finset.range m,
        if (rows i).N ≤ 4 * Complex.normSq (outerRows m rows coeffs n i).z
        then (rows i).weight else 0 := outerRetention_weighted_mass m n rows coeffs h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hSigned i (Finset.mem_range.mp hi)]

/-! Uniform disjoint word-array copying with charged memory and control. -/

/-- Count in index0, source in index15, destination in index16. -/
def copyWordsProgram : Program := [
  .indexLiteral 1 0 1,
  .indexLiteral 2 1 2,
  .indexLiteral 6 0 3,
  .indexAdd 3 15 6 4,
  .indexAdd 5 16 6 5,
  .indexBranchLT 1 0 6 11,
  .read 8 3 7,
  .write 5 8 8,
  .indexAdd 3 3 2 9,
  .indexAdd 5 5 2 10,
  .indexAdd 1 1 2 5,
  .halt]

theorem copyWordsProgram_length : copyWordsProgram.length = 12 := by rfl

noncomputable def copyWordsRound (s : MachineState) (v : ℝ) : MachineState :=
  {s with
    pc := 10
    registers := Function.update s.registers 8 v
    indices := Function.update (Function.update s.indices 3 (s.indices 3 + 1)) 5 (s.indices 5 + 1)
    memory := Function.update s.memory (s.indices 5) v}

theorem copyWordsProgram_body (s : MachineState) (v : ℝ)
    (hpc : s.pc = 6) (h1 : s.indices 2 = 1) (hv : s.memory (s.indices 3) = v) :
    execute copyWordsProgram 4 s = some (copyWordsRound s v) := by
  simp [execute, step, copyWordsProgram, hpc, h1, hv, copyWordsRound]

noncomputable def copyWordsInvariant (source destination : ℕ) (memory : ℕ → ℝ)
    (j : ℕ) (s : MachineState) : Prop :=
  s.indices 3 = source + j ∧ s.indices 5 = destination + j ∧
    s.memory = memoryBlockWrite memory destination j (fun r => memory (source + r))

theorem copyWordsProgram_loop (count source destination : ℕ) (memory : ℕ → ℝ)
    (hSeparate : destination + count ≤ source ∨ source + count ≤ destination)
    (s : MachineState) (hpc : s.pc = 5) (hzero : s.indices 1 = 0)
    (hcount : s.indices 0 = count) (h1 : s.indices 2 = 1)
    (hInv : copyWordsInvariant source destination memory 0 s) :
    ∃ (t : ℕ) (s' : MachineState),
      execute copyWordsProgram t s = some s' ∧ Halted copyWordsProgram s' ∧
      s'.memory = memoryBlockWrite memory destination count (fun r => memory (source + r)) ∧
      t ≤ 6 * count + 1 := by
  have hguard : copyWordsProgram[5]? = some (.indexBranchLT 1 0 6 11) := rfl
  have hinc : copyWordsProgram[10]? = some (.indexAdd 1 1 2 5) := rfl
  have hbody : ∀ (j : ℕ) (a : MachineState), j < count → a.pc = 5 → a.indices 1 = j →
      a.indices 0 = count → a.indices 2 = 1 → copyWordsInvariant source destination memory j a →
      ∃ (t : ℕ) (b : MachineState), execute copyWordsProgram t {a with pc := 6} = some b ∧ t ≤ 4 ∧
        b.pc = 10 ∧ b.indices 1 = j ∧ b.indices 0 = count ∧ b.indices 2 = 1 ∧
        copyWordsInvariant source destination memory (j + 1) (countedLoopBump b 1 2 5) := by
    intro j a hj _ hc hl ho hi
    rcases hi with ⟨hSource, hDestination, hMemory⟩
    have hv : a.memory (a.indices 3) = memory (source + j) := by
      rw [hSource, hMemory]
      exact memoryBlockWrite_outside memory destination j (fun r => memory (source + r))
        (source + j) (by omega)
    let b := copyWordsRound {a with pc := 6} (memory (source + j))
    have he := copyWordsProgram_body {a with pc := 6} _ rfl ho hv
    refine ⟨4, b, he, le_rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simpa [b, copyWordsRound] using hc
    · simpa [b, copyWordsRound] using hl
    · simpa [b, copyWordsRound] using ho
    · refine ⟨?_, ?_, ?_⟩
      · simp [b, copyWordsRound, countedLoopBump, hSource, Nat.add_assoc]
      · simp [b, copyWordsRound, countedLoopBump, hDestination, Nat.add_assoc]
      · change Function.update a.memory (a.indices 5) (memory (source + j)) = _
        rw [hMemory, hDestination, memoryBlockWrite_succ]
  obtain ⟨t, final, he, hp, hc, hl, ho, hi, ht⟩ := countedLoop_execution copyWordsProgram
    1 0 2 5 6 10 11 count 4 (by omega) (by omega) hguard hinc
    (copyWordsInvariant source destination memory) hbody count 0 s (by omega) hpc hzero hcount h1 hInv
  exact ⟨t, final, he, by simp [Halted, hp, copyWordsProgram], hi.2.2, by omega⟩

noncomputable def copyWordsReady (s : MachineState) (source destination : ℕ) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 1 0) 2 1) 6 0) 3 source) 5 destination}

theorem copyWordsProgram_setup (s : MachineState) (source destination : ℕ)
    (hpc : s.pc = 0) (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination) :
    execute copyWordsProgram 5 s = some (copyWordsReady s source destination) := by
  simp [execute, step, copyWordsProgram, hpc, hSource, hDestination, copyWordsReady]

theorem copyWordsProgram_keeps_count : programKeepsIndex copyWordsProgram 0 := by
  unfold programKeepsIndex
  decide

theorem copyWordsProgram_index_writes : programIndexWritesBelow copyWordsProgram 7 := by
  unfold programIndexWritesBelow
  decide

/-- Ordinary word copying between disjoint half-open intervals, in either order.
The full setup, every read/write and all counters/guards are charged. -/
theorem copyWordsProgram_correct (count source destination : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = count)
    (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination)
    (hSeparate : destination + count ≤ source ∨ source + count ≤ destination) :
    ∃ (t : ℕ) (s' : MachineState),
      execute copyWordsProgram t s = some s' ∧ Halted copyWordsProgram s' ∧
      (∀ j < count, s'.memory (destination + j) = s.memory (source + j)) ∧
      (∀ k, k < destination ∨ destination + count ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = count ∧ (∀ r, 7 ≤ r → s'.indices r = s.indices r) ∧ t ≤ 6 * count + 6 := by
  have hInv : copyWordsInvariant source destination s.memory 0 (copyWordsReady s source destination) := by
    simp [copyWordsInvariant, copyWordsReady, memoryBlockWrite_zero]
  obtain ⟨t, final, he, hh, hMemory, ht⟩ := copyWordsProgram_loop count source destination s.memory hSeparate
    (copyWordsReady s source destination) rfl (by simp [copyWordsReady])
    (by simpa [copyWordsReady] using hCount) (by simp [copyWordsReady]) hInv
  have hExec : execute copyWordsProgram (5 + t) s = some final := by
    rw [execute_add, copyWordsProgram_setup s source destination hpc hSource hDestination, Option.bind_some]
    exact he
  refine ⟨5 + t, final, hExec, hh, ?_, ?_, ?_, ?_, by omega⟩
  · intro j hj
    rw [hMemory]
    exact memoryBlockWrite_inside s.memory destination count (fun r => s.memory (source + r)) j hj
  · intro k hk
    rw [hMemory]
    exact memoryBlockWrite_outside s.memory destination count (fun r => s.memory (source + r)) k hk
  · exact (execute_keeps_index copyWordsProgram 0 (5 + t) s final copyWordsProgram_keeps_count hExec).trans hCount
  · exact execute_keeps_large_indices copyWordsProgram 7 (5 + t) s final copyWordsProgram_index_writes hExec

theorem copyWords_in_caller (before after : Program) (stop : Instruction)
    (count source destination : ℕ) (s : MachineState) (hpc : s.pc = before.length)
    (hCount : s.indices 0 = count) (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination)
    (hSeparate : destination + count ≤ source ∨ source + count ≤ destination) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (embedProgram before copyWordsProgram after stop) t s = some s' ∧
      (embedProgram before copyWordsProgram after stop)[s'.pc]? = some stop ∧
      (∀ j < count, s'.memory (destination + j) = s.memory (source + j)) ∧
      (∀ k, k < destination ∨ destination + count ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = count ∧ (∀ r, 7 ≤ r → s'.indices r = s.indices r) ∧ t ≤ 6 * count + 6 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hWords, hOutside, hDim, hMeta, ht⟩ :=
    copyWordsProgram_correct count source destination initial rfl hCount hSource hDestination hSeparate
  have hstart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨t, relocateState before.length final, ?_, ?_, hWords, hOutside, hDim, hMeta, ht⟩
  · simpa only [hstart] using embedProgram_execute before copyWordsProgram after stop t initial final he
  · exact embedProgram_halt_target before copyWordsProgram after stop final hh

/-! Executable retained-weight mask and generic row-action population loop. -/

/-- Retain the old weight exactly when the first signed form reaches half its
root-mean-square magnitude. The strict bad comparison retains equality. -/
noncomputable def maskCacheRow (row : SignScoreRow) : SignScoreRow :=
  {row with weight := if 4 * Complex.normSq row.z < row.N then 0 else row.weight}

def maskMarginExpr : FieldExpr :=
  .binary .sub
    (.binary .mul (.lit 4) (.binary .add (.binary .mul (.reg 0) (.reg 0)) (.binary .mul (.reg 1) (.reg 1))))
    (.reg 6)

theorem maskMarginExpr_size : maskMarginExpr.size = 11 := by rfl

theorem maskMarginExpr_bound : maskMarginExpr.variableBound = 7 := by rfl

theorem maskMarginExpr_value (env : ℕ → ℝ) (row : SignScoreRow)
    (h0 : env 0 = row.z.re) (h1 : env 1 = row.z.im) (h6 : env 6 = row.N) :
    maskMarginExpr.value env = some (4 * Complex.normSq row.z - row.N) := by
  simp [maskMarginExpr, FieldExpr.value, fieldOpValue, h0, h1, h6, Complex.normSq_apply]

def maskRowPrefix : Program := loadRowInstructions 0 ++ [.literal 11 0 17]

def maskRowTail : Program :=
  [.branchLT 32 11 29 30, .literal 7 0 30, .indexSub 3 3 4 31] ++
    storeRowInstructions 31 ++ [.halt]

def maskRowProgram : Program := maskRowPrefix ++ maskMarginExpr.compile 17 32 ++ maskRowTail

theorem maskRowProgram_length : maskRowProgram.length = 48 := by
  simp [maskRowProgram, maskRowPrefix, maskRowTail, loadRowInstructions, storeRowInstructions,
    FieldExpr.compile_length, maskMarginExpr_size]

theorem maskRowProgram_tail_at (j : ℕ) (hj : j < 20) :
    maskRowProgram[28 + j]? = maskRowTail[j]? := by
  have hlen : (maskRowPrefix ++ maskMarginExpr.compile 17 32).length = 28 := by
    simp [maskRowPrefix, loadRowInstructions, FieldExpr.compile_length, maskMarginExpr_size]
  have hp : maskRowProgram = (maskRowPrefix ++ maskMarginExpr.compile 17 32) ++ maskRowTail ++ [] := by
    simp only [maskRowProgram, List.append_nil, List.append_assoc]
  simpa only [hlen] using coordinateSegment_lookup maskRowProgram _ _ _ hp j
    (by simpa [maskRowTail, storeRowInstructions] using hj)

theorem maskRowProgram_load_margin (s : MachineState) (row : SignScoreRow)
    (hpc : s.pc = 0) (h1 : s.indices 2 = 1)
    (hmem : ∀ j < 8, s.memory (s.indices 3 + j) = row.registers j) :
    ∃ updated : MachineState,
      execute maskRowProgram 28 s = some updated ∧ updated.pc = 28 ∧
      updated.registers 32 = 4 * Complex.normSq row.z - row.N ∧ updated.registers 11 = 0 ∧
      (∀ j < 8, updated.registers j = row.registers j) ∧
      updated.indices = Function.update s.indices 3 (s.indices 3 + 8) ∧ updated.memory = s.memory := by
  have hread : ∀ j < 8, maskRowProgram[0 + 2 * j]? = some (.read j 3 (0 + 2 * j + 1)) := by
    intro j hj
    interval_cases j <;> rfl
  have haddress : ∀ j < 8, maskRowProgram[0 + 2 * j + 1]? =
      some (.indexAdd 3 3 2 (0 + 2 * (j + 1))) := by
    intro j hj
    interval_cases j <;> rfl
  have hzero : loadRowPartial s 0 0 = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = 0 at hpc
      subst pc
      simp [loadRowPartial]
  let loaded := loadRowPartial s 0 8
  have heLoad : execute maskRowProgram 16 s = some loaded := by
    simpa only [hzero] using loadRowPartial_execution maskRowProgram s 0 8 h1 hread haddress
  have hLoaded : ∀ r < 8, loaded.registers r = row.registers r := by
    intro r hr
    simpa [loaded, loadRowPartial, hr] using hmem r hr
  let zeroed : MachineState := {loaded with pc := 17, registers := Function.update loaded.registers 11 0}
  have hLiteral : maskRowProgram[16]? = some (.literal 11 0 17) := rfl
  have heLiteral : execute maskRowProgram 1 loaded = some zeroed := by
    simp [execute, step, loaded, loadRowPartial, hLiteral, zeroed]
  have hValue : maskMarginExpr.value zeroed.registers = some (4 * Complex.normSq row.z - row.N) := by
    apply maskMarginExpr_value
    · simpa [zeroed, SignScoreRow.registers, scalarSignScoreRegisters] using hLoaded 0 (by omega)
    · simpa [zeroed, SignScoreRow.registers, scalarSignScoreRegisters] using hLoaded 1 (by omega)
    · simpa [zeroed, SignScoreRow.registers, scalarSignScoreRegisters] using hLoaded 6 (by omega)
  obtain ⟨updated, heMargin, hMargin, hpMargin, hFrame, hIndices, hMemory⟩ :=
    FieldExpr.compiled_block_correct maskMarginExpr maskRowPrefix maskRowTail 32 zeroed
      (4 * Complex.normSq row.z - row.N) rfl (by rw [maskMarginExpr_bound]; omega) hValue
  have heMargin' : execute maskRowProgram 11 zeroed = some updated := heMargin
  refine ⟨updated, ?_, hpMargin, hMargin, ?_, ?_, hIndices, hMemory⟩
  · exact coordinateExecute_trans _ _ _ _ _ _ (coordinateExecute_trans _ _ _ _ _ _ heLoad heLiteral) heMargin'
  · simpa [zeroed] using hFrame 11 (by omega)
  · intro r hr
    simpa [zeroed, show r ≠ 11 by omega] using (hFrame r (by omega)).trans (by
      simpa [zeroed, show r ≠ 11 by omega] using hLoaded r hr)

noncomputable def maskRowChosen (s : MachineState) (row : SignScoreRow) : MachineState :=
  {s with pc := 30, registers :=
    if 4 * Complex.normSq row.z < row.N then Function.update s.registers 7 0 else s.registers}

theorem maskRowProgram_choose (s : MachineState) (row : SignScoreRow)
    (hpc : s.pc = 28) (hMargin : s.registers 32 = 4 * Complex.normSq row.z - row.N)
    (hZero : s.registers 11 = 0) (hRow : ∀ r < 8, s.registers r = row.registers r) :
    ∃ t : ℕ, execute maskRowProgram t s = some (maskRowChosen s row) ∧ t ≤ 2 ∧
      (∀ r < 8, (maskRowChosen s row).registers r = (maskCacheRow row).registers r) := by
  have hBranch : maskRowProgram[28]? = some (.branchLT 32 11 29 30) := maskRowProgram_tail_at 0 (by omega)
  have hLiteral : maskRowProgram[29]? = some (.literal 7 0 30) := maskRowProgram_tail_at 1 (by omega)
  have hRegisters : ∀ r < 8, (maskRowChosen s row).registers r = (maskCacheRow row).registers r := by
    intro r hr
    by_cases hBad : 4 * Complex.normSq row.z < row.N
    · interval_cases r <;>
        simp [maskRowChosen, maskCacheRow, hBad, SignScoreRow.registers, scalarSignScoreRegisters,
          hRow 0 (by omega), hRow 1 (by omega), hRow 2 (by omega), hRow 3 (by omega),
          hRow 4 (by omega), hRow 5 (by omega), hRow 6 (by omega), hRow 7 (by omega)]
    · simpa [maskRowChosen, maskCacheRow, hBad] using hRow r hr
  by_cases hBad : 4 * Complex.normSq row.z < row.N
  · refine ⟨2, ?_, by omega, hRegisters⟩
    have hDiff : 4 * Complex.normSq row.z - row.N < 0 := by linarith
    simp [execute, step, hpc, hBranch, hLiteral, hMargin, hZero, hDiff, maskRowChosen, hBad]
  · refine ⟨1, ?_, by omega, hRegisters⟩
    have hDiff : ¬ 4 * Complex.normSq row.z - row.N < 0 := by linarith
    simp [execute, step, hpc, hBranch, hMargin, hZero, hDiff, maskRowChosen, hBad]

theorem maskRowProgram_store_at (j : ℕ) (hj : j < 16) :
    maskRowProgram[31 + j]? = (storeRowInstructions 31)[j]? := by
  interval_cases j <;> rfl

/-- Exact stored retained-weight update, with equality retained. No division or
square-root operation is used in the threshold comparison. -/
theorem maskRowProgram_correct (s : MachineState) (row : SignScoreRow)
    (hpc : s.pc = 0) (h1 : s.indices 2 = 1) (h8 : s.indices 4 = 8)
    (hmem : ∀ j < 8, s.memory (s.indices 3 + j) = row.registers j) :
    ∃ (t : ℕ) (s' : MachineState),
      execute maskRowProgram t s = some s' ∧ Halted maskRowProgram s' ∧
      (∀ j < 8, s'.memory (s.indices 3 + j) = (maskCacheRow row).registers j) ∧
      (∀ k, k < s.indices 3 ∨ s.indices 3 + 8 ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 3 = s.indices 3 + 8 ∧ (∀ r, r ≠ 3 → s'.indices r = s.indices r) ∧ t ≤ 47 := by
  obtain ⟨updated, heMargin, hpUpdated, hMargin, hZero, hRow, hIndices, hMemory⟩ :=
    maskRowProgram_load_margin s row hpc h1 hmem
  obtain ⟨tc, heChoose, htChoose, hChosenRow⟩ := maskRowProgram_choose updated row hpUpdated hMargin hZero hRow
  let chosen := maskRowChosen updated row
  have hidx3 : chosen.indices 3 = s.indices 3 + 8 := by simp [chosen, maskRowChosen, hIndices]
  have hidx2 : chosen.indices 2 = 1 := by simpa [chosen, maskRowChosen, hIndices] using h1
  have hidx4 : chosen.indices 4 = 8 := by simpa [chosen, maskRowChosen, hIndices] using h8
  have hReset : maskRowProgram[30]? = some (.indexSub 3 3 4 31) := maskRowProgram_tail_at 2 (by omega)
  let rewound : MachineState := {chosen with pc := 31, indices := Function.update chosen.indices 3 (s.indices 3)}
  have hpChosen : chosen.pc = 30 := rfl
  have heReset : execute maskRowProgram 1 chosen = some rewound := by
    simp [execute, step, hpChosen, hReset, hidx3, hidx4, rewound]
  have hWrite : ∀ j < 8, maskRowProgram[31 + 2 * j]? = some (.write 3 j (31 + 2 * j + 1)) := by
    intro j hj
    rw [maskRowProgram_store_at _ (by omega)]
    interval_cases j <;> rfl
  have hAddress : ∀ j < 8, maskRowProgram[31 + 2 * j + 1]? =
      some (.indexAdd 3 3 2 (31 + 2 * (j + 1))) := by
    intro j hj
    rw [show 31 + 2 * j + 1 = 31 + (2 * j + 1) by omega, maskRowProgram_store_at _ (by omega)]
    interval_cases j <;> rfl
  have hStoreZero : storeRowPartial rewound 31 0 = rewound := by simp [storeRowPartial, rewound, memoryBlockWrite_zero]
  let final := storeRowPartial rewound 31 8
  have heStore : execute maskRowProgram 16 rewound = some final := by
    simpa only [hStoreZero] using storeRowPartial_execution maskRowProgram rewound 31 8
      (by simpa [rewound] using hidx2) hWrite hAddress
  have hePrefix : execute maskRowProgram (28 + tc + 1) s = some rewound :=
    coordinateExecute_trans _ _ _ _ _ _ (coordinateExecute_trans _ _ _ _ _ _ heMargin heChoose) heReset
  have heAll : execute maskRowProgram (28 + tc + 1 + 16) s = some final :=
    coordinateExecute_trans _ _ _ _ _ _ hePrefix heStore
  have hmOriginal : rewound.memory = s.memory := hMemory
  refine ⟨28 + tc + 1 + 16, final, heAll, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · exact maskRowProgram_tail_at 19 (by omega)
  · intro r hr
    have h := memoryBlockWrite_inside rewound.memory (rewound.indices 3) 8 rewound.registers r hr
    calc
      final.memory (s.indices 3 + r) = chosen.registers r := by
        simpa [final, storeRowPartial, rewound] using h
      _ = (maskCacheRow row).registers r := hChosenRow r hr
  · intro k hk
    have h := memoryBlockWrite_outside rewound.memory (rewound.indices 3) 8 rewound.registers k
      (by simpa [rewound] using hk)
    simpa only [final, storeRowPartial, hmOriginal] using h
  · simp [final, storeRowPartial, rewound]
  · intro r hr
    simp [final, storeRowPartial, rewound, chosen, maskRowChosen, hr, hIndices]

theorem maskRow_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (row : SignScoreRow) (hpc : s.pc = before.length)
    (h1 : s.indices 2 = 1) (h8 : s.indices 4 = 8)
    (hmem : ∀ j < 8, s.memory (s.indices 3 + j) = row.registers j) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (embedProgram before maskRowProgram after stop) t s = some s' ∧
      (embedProgram before maskRowProgram after stop)[s'.pc]? = some stop ∧
      (∀ j < 8, s'.memory (s.indices 3 + j) = (maskCacheRow row).registers j) ∧
      (∀ k, k < s.indices 3 ∨ s.indices 3 + 8 ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 3 = s.indices 3 + 8 ∧ (∀ r, r ≠ 3 → s'.indices r = s.indices r) ∧ t ≤ 47 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hStored, hOutside, hPointer, hIndices, ht⟩ :=
    maskRowProgram_correct initial row rfl h1 h8 hmem
  have hstart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨t, relocateState before.length final, ?_, ?_, hStored, hOutside, hPointer, hIndices, ht⟩
  · simpa only [hstart] using embedProgram_execute before maskRowProgram after stop t initial final he
  · exact embedProgram_halt_target before maskRowProgram after stop final hh

/-- A row primitive contract with an actual trace, halt and complete outside-row
memory/index frame. This is proved for each primitive, never used as an axiom. -/
def StoredRowAction (p : Program) (transform : SignScoreRow → SignScoreRow) (C : ℕ) : Prop :=
  ∀ (s : MachineState) (row : SignScoreRow), s.pc = 0 → s.indices 2 = 1 → s.indices 4 = 8 →
    (∀ j < 8, s.memory (s.indices 3 + j) = row.registers j) →
    ∃ (t : ℕ) (s' : MachineState), execute p t s = some s' ∧ Halted p s' ∧
      (∀ j < 8, s'.memory (s.indices 3 + j) = (transform row).registers j) ∧
      (∀ k, k < s.indices 3 ∨ s.indices 3 + 8 ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 3 = s.indices 3 + 8 ∧ (∀ r, r ≠ 3 → s'.indices r = s.indices r) ∧ t ≤ C

theorem storedRowAction_in_caller (p : Program) (transform : SignScoreRow → SignScoreRow) (C : ℕ)
    (hAction : StoredRowAction p transform C) (before after : Program) (stop : Instruction)
    (s : MachineState) (row : SignScoreRow) (hpc : s.pc = before.length)
    (h1 : s.indices 2 = 1) (h8 : s.indices 4 = 8)
    (hmem : ∀ j < 8, s.memory (s.indices 3 + j) = row.registers j) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (embedProgram before p after stop) t s = some s' ∧
      (embedProgram before p after stop)[s'.pc]? = some stop ∧
      (∀ j < 8, s'.memory (s.indices 3 + j) = (transform row).registers j) ∧
      (∀ k, k < s.indices 3 ∨ s.indices 3 + 8 ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 3 = s.indices 3 + 8 ∧ (∀ r, r ≠ 3 → s'.indices r = s.indices r) ∧ t ≤ C := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hStored, hOutside, hPointer, hIndices, ht⟩ := hAction initial row rfl h1 h8 hmem
  have hstart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨t, relocateState before.length final, ?_, ?_, hStored, hOutside, hPointer, hIndices, ht⟩
  · simpa only [hstart] using embedProgram_execute before p after stop t initial final he
  · exact embedProgram_halt_target before p after stop final hh

def rowActionPopulationPrefix (p : Program) : Program := [
  .indexLiteral 1 0 1, .indexLiteral 2 1 2, .indexLiteral 4 8 3, .indexLiteral 3 0 4,
  .indexBranchLT 1 0 5 (p.length + 5)]

def rowActionPopulationProgram (p : Program) : Program :=
  embedProgram (rowActionPopulationPrefix p) p [.halt] (.indexAdd 1 1 2 4)

theorem rowActionPopulationProgram_length (p : Program) :
    (rowActionPopulationProgram p).length = p.length + 6 := by
  simp [rowActionPopulationProgram, rowActionPopulationPrefix, embedProgram]

theorem rowActionPopulationProgram_prefix (p : Program) (j : ℕ) (hj : j < 5) :
    (rowActionPopulationProgram p)[j]? = (rowActionPopulationPrefix p)[j]? := by
  unfold rowActionPopulationProgram embedProgram
  rw [List.append_assoc]
  exact List.getElem?_append_left (by simpa [rowActionPopulationPrefix] using hj)

theorem rowActionPopulationProgram_loop (p : Program) (transform : SignScoreRow → SignScoreRow) (C : ℕ)
    (hAction : StoredRowAction p transform C)
    (m : ℕ) (rows : ℕ → SignScoreRow) (memory : ℕ → ℝ) (indices : ℕ → ℕ)
    (s : MachineState) (hpc : s.pc = 4) (hzero : s.indices 1 = 0)
    (hm : s.indices 0 = m) (h1 : s.indices 2 = 1)
    (hInv : assignmentPopulationInvariant m rows transform memory indices 0 s) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (rowActionPopulationProgram p) t s = some s' ∧ Halted (rowActionPopulationProgram p) s' ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) = (transform (rows i)).registers r) ∧
      (∀ k, 8 * m ≤ k → s'.memory k = memory k) ∧
      s'.indices 0 = m ∧ (∀ r, 5 ≤ r → s'.indices r = indices r) ∧ t ≤ m * (C + 2) + 1 := by
  have hguard : (rowActionPopulationProgram p)[4]? = some (.indexBranchLT 1 0 5 (p.length + 5)) :=
    rowActionPopulationProgram_prefix p 4 (by omega)
  have hbody : ∀ (j : ℕ) (a : MachineState), j < m → a.pc = 4 → a.indices 1 = j →
      a.indices 0 = m → a.indices 2 = 1 → assignmentPopulationInvariant m rows transform memory indices j a →
      ∃ (t : ℕ) (b : MachineState), execute (rowActionPopulationProgram p) t {a with pc := 5} = some b ∧ t ≤ C ∧
        (rowActionPopulationProgram p)[b.pc]? = some (.indexAdd 1 1 2 4) ∧
        b.indices 1 = j ∧ b.indices 0 = m ∧ b.indices 2 = 1 ∧
        assignmentPopulationInvariant m rows transform memory indices (j + 1) (countedLoopBump b 1 2 4) := by
    intro j a hj _ hCounter hDim hOne hi
    rcases hi with ⟨hPointer, hEight, hRows, hTail, hMeta⟩
    have hCurrent : ∀ r < 8, a.memory (a.indices 3 + r) = (rows j).registers r := by
      intro r hr
      simpa [hPointer] using hRows j hj r hr
    obtain ⟨t, b, he, hat, hStored, hOutside, hNextPointer, hIndices, ht⟩ :=
      storedRowAction_in_caller p transform C hAction (rowActionPopulationPrefix p) [.halt]
        (.indexAdd 1 1 2 4) {a with pc := 5} (rows j) rfl hOne hEight hCurrent
    refine ⟨t, b, he, ht, hat, (hIndices 1 (by omega)).trans hCounter,
      (hIndices 0 (by omega)).trans hDim, (hIndices 2 (by omega)).trans hOne, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [countedLoopBump, hPointer, Nat.mul_add] using hNextPointer
    · simpa [countedLoopBump] using (hIndices 4 (by omega)).trans hEight
    · intro i hi r hr
      by_cases hij : i = j
      · subst i
        simpa [countedLoopBump, hPointer] using hStored r hr
      · have hout : 8 * i + r < a.indices 3 ∨ a.indices 3 + 8 ≤ 8 * i + r := by rw [hPointer]; omega
        change b.memory (8 * i + r) = _
        rw [hOutside _ hout]
        have hcompare : (i < j + 1) ↔ (i < j) := by omega
        simpa only [hcompare] using hRows i hi r hr
    · intro k hk
      exact (hOutside k (Or.inr (by rw [hPointer]; omega))).trans (hTail k hk)
    · intro r hr
      simpa [countedLoopBump, show r ≠ 1 by omega] using (hIndices r (by omega)).trans (hMeta r hr)
  obtain ⟨t, final, he, hp, hc, hl, ho, hi, ht⟩ := countedLoop_execution_at
    (rowActionPopulationProgram p) 1 0 2 4 5 (p.length + 5) m C (by omega) (by omega)
    hguard (assignmentPopulationInvariant m rows transform memory indices) hbody m 0 s (by omega)
    hpc hzero hm h1 hInv
  rcases hi with ⟨hPointer, hEight, hRows, hTail, hMeta⟩
  refine ⟨t, final, he, ?_, ?_, hTail, hl, hMeta, ht⟩
  · have hlen : ((rowActionPopulationPrefix p) ++ p.map (relocateInstruction 5 (.indexAdd 1 1 2 4))).length =
        p.length + 5 := by simp [rowActionPopulationPrefix]
    unfold Halted
    rw [hp, ← hlen]
    exact instruction_at_prefix _ [] .halt
  · intro i hi r hr
    simpa only [hi, ite_true] using hRows i hi r hr

theorem rowActionPopulationProgram_correct (p : Program) (transform : SignScoreRow → SignScoreRow) (C : ℕ)
    (hAction : StoredRowAction p transform C)
    (m : ℕ) (rows : ℕ → SignScoreRow) (s : MachineState) (hpc : s.pc = 0) (hm : s.indices 0 = m)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (rowActionPopulationProgram p) t s = some s' ∧ Halted (rowActionPopulationProgram p) s' ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) = (transform (rows i)).registers r) ∧
      (∀ k, 8 * m ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ (∀ r, 5 ≤ r → s'.indices r = s.indices r) ∧ t ≤ m * (C + 2) + 5 := by
  have heSetup : execute (rowActionPopulationProgram p) 4 s = some (assignmentPopulationReady s) := by
    have hp0 := rowActionPopulationProgram_prefix p 0 (by omega)
    have hp1 := rowActionPopulationProgram_prefix p 1 (by omega)
    have hp2 := rowActionPopulationProgram_prefix p 2 (by omega)
    have hp3 := rowActionPopulationProgram_prefix p 3 (by omega)
    simp [execute, step, hpc, hp0, hp1, hp2, hp3, rowActionPopulationPrefix, assignmentPopulationReady]
  have hInv : assignmentPopulationInvariant m rows transform s.memory s.indices 0 (assignmentPopulationReady s) := by
    refine ⟨by simp [assignmentPopulationReady], by simp [assignmentPopulationReady], ?_, fun _ _ => rfl, ?_⟩
    · simpa only [assignmentPopulationReady, Nat.not_lt_zero, ite_false] using hRows
    · intro r hr
      simp [assignmentPopulationReady, show r ≠ 1 by omega, show r ≠ 2 by omega,
        show r ≠ 3 by omega, show r ≠ 4 by omega]
  obtain ⟨t, final, he, hh, hStored, hTail, hDim, hMeta, ht⟩ :=
    rowActionPopulationProgram_loop p transform C hAction m rows s.memory s.indices (assignmentPopulationReady s)
      rfl (by simp [assignmentPopulationReady]) (by simpa [assignmentPopulationReady] using hm)
      (by simp [assignmentPopulationReady]) hInv
  refine ⟨4 + t, final, ?_, hh, hStored, hTail, hDim, hMeta, by omega⟩
  exact coordinateExecute_trans _ _ _ _ _ _ heSetup he

theorem maskRowAction : StoredRowAction maskRowProgram maskCacheRow 47 := by
  exact maskRowProgram_correct

theorem maskPopulationProgram_correct (m : ℕ) (rows : ℕ → SignScoreRow) (s : MachineState)
    (hpc : s.pc = 0) (hm : s.indices 0 = m)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (rowActionPopulationProgram maskRowProgram) t s = some s' ∧
      Halted (rowActionPopulationProgram maskRowProgram) s' ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) = (maskCacheRow (rows i)).registers r) ∧
      (∀ k, 8 * m ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ (∀ r, 5 ≤ r → s'.indices r = s.indices r) ∧ t ≤ 49 * m + 5 := by
  simpa only [show 47 + 2 = 49 by rfl, Nat.mul_comm m 49] using
    rowActionPopulationProgram_correct maskRowProgram maskCacheRow 47 maskRowAction m rows s hpc hm hRows

theorem rowActionPopulation_in_caller (p : Program) (transform : SignScoreRow → SignScoreRow) (C : ℕ)
    (hAction : StoredRowAction p transform C) (before after : Program) (stop : Instruction)
    (m : ℕ) (rows : ℕ → SignScoreRow) (s : MachineState) (hpc : s.pc = before.length) (hm : s.indices 0 = m)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (embedProgram before (rowActionPopulationProgram p) after stop) t s = some s' ∧
      (embedProgram before (rowActionPopulationProgram p) after stop)[s'.pc]? = some stop ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) = (transform (rows i)).registers r) ∧
      (∀ k, 8 * m ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ (∀ r, 5 ≤ r → s'.indices r = s.indices r) ∧ t ≤ m * (C + 2) + 5 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hStored, hTail, hDim, hMeta, ht⟩ :=
    rowActionPopulationProgram_correct p transform C hAction m rows initial rfl hm hRows
  have hstart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨t, relocateState before.length final, ?_, ?_, hStored, hTail, hDim, hMeta, ht⟩
  · simpa only [hstart] using embedProgram_execute before (rowActionPopulationProgram p) after stop t initial final he
  · exact embedProgram_halt_target before (rowActionPopulationProgram p) after stop final hh

theorem maskPopulation_in_caller (before after : Program) (stop : Instruction)
    (m : ℕ) (rows : ℕ → SignScoreRow) (s : MachineState) (hpc : s.pc = before.length) (hm : s.indices 0 = m)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (embedProgram before (rowActionPopulationProgram maskRowProgram) after stop) t s = some s' ∧
      (embedProgram before (rowActionPopulationProgram maskRowProgram) after stop)[s'.pc]? = some stop ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) = (maskCacheRow (rows i)).registers r) ∧
      (∀ k, 8 * m ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ (∀ r, 5 ≤ r → s'.indices r = s.indices r) ∧ t ≤ 49 * m + 5 := by
  simpa only [show 47 + 2 = 49 by rfl, Nat.mul_comm m 49] using
    rowActionPopulation_in_caller maskRowProgram maskCacheRow 47 maskRowAction before after stop m rows s hpc hm hRows

/-! Actual negative-moment accumulation and canonical initialization bridge. -/

open scoped BigOperators

/-! Independent operational negative-moment accumulation; imports frozen351. -/

noncomputable def negativeMomentRows (rows : ℕ → SignScoreRow)
    (coeffs : ℕ → ℕ → ℂ) : ℕ → ℕ → SignScoreRow
  | 0 => rows
  | j + 1 => fun i => cacheAdvancedRow (negativeMomentRows rows coeffs j i) (coeffs j i) 0

theorem negativeMomentRows_fixed (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℕ → ℂ) (j i : ℕ) :
    (negativeMomentRows rows coeffs j i).z = (rows i).z ∧
    (negativeMomentRows rows coeffs j i).N = (rows i).N ∧
    (negativeMomentRows rows coeffs j i).weight = (rows i).weight := by
  induction j with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ j ih => simpa [negativeMomentRows, cacheAdvancedRow] using ih

theorem negativeMomentRows_S (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℕ → ℂ) (j i : ℕ) :
    (negativeMomentRows rows coeffs j i).S = (rows i).S -
      ∑ k ∈ Finset.range j, Complex.normSq (coeffs k i) := by
  induction j with
  | zero => simp [negativeMomentRows]
  | succ j ih =>
    change (negativeMomentRows rows coeffs j i).S - Complex.normSq (coeffs j i) = _
    rw [ih, Finset.sum_range_succ]
    ring

theorem negativeMomentRows_T (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℕ → ℂ) (j i : ℕ) :
    (negativeMomentRows rows coeffs j i).T = (rows i).T -
      ∑ k ∈ Finset.range j, (coeffs k i) ^ 2 := by
  induction j with
  | zero => simp [negativeMomentRows]
  | succ j ih =>
    change (negativeMomentRows rows coeffs j i).T - (coeffs j i) ^ 2 = _
    rw [ih, Finset.sum_range_succ]
    ring

theorem negativeMomentRows_U (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℕ → ℂ) (j i : ℕ) :
    (negativeMomentRows rows coeffs j i).U = (rows i).U -
      ∑ k ∈ Finset.range j, (Complex.normSq (coeffs k i)) ^ 2 := by
  induction j with
  | zero => simp [negativeMomentRows]
  | succ j ih =>
    change (negativeMomentRows rows coeffs j i).U - (Complex.normSq (coeffs j i)) ^ 2 = _
    rw [ih, Finset.sum_range_succ]
    ring

def momentPrefix : Program := [
  .indexLiteral 10 1 1, .indexLiteral 11 0 2,
  .indexLiteral 6 10 3, .indexMul 13 0 6 4,
  .indexLiteral 6 3 5, .indexAdd 13 13 6 6,
  .indexLiteral 6 2 7, .indexMul 5 12 0 8,
  .indexMul 5 5 6 9, .indexAdd 14 13 5 10,
  .indexBranchLT 11 12 11 130]

def momentCopyCode : Program :=
  copyColumnProgram.map (relocateInstruction 11 (.indexAdd 13 5 6 26))
def momentZeroLiteral : Program := [.literal 10 0 27]
def momentBeforeAdvance : Program := momentPrefix ++ momentCopyCode ++ momentZeroLiteral
def momentAdvanceCode : Program :=
  populationCacheProgram.map (relocateInstruction 27 (.indexAdd 11 11 10 10))
def momentProgram : Program := momentBeforeAdvance ++ momentAdvanceCode ++ [.halt]

theorem moment_context_lengths : momentPrefix.length = 11 ∧
    momentBeforeAdvance.length = 27 ∧ momentProgram.length = 131 := by
  simp [momentPrefix, momentBeforeAdvance, momentProgram, momentCopyCode,
    momentZeroLiteral, momentAdvanceCode, copyColumnProgram_length, populationCacheProgram_length]

theorem momentProgram_copy : momentProgram = embedProgram momentPrefix copyColumnProgram
    (momentZeroLiteral ++ momentAdvanceCode ++ [.halt]) (.indexAdd 13 5 6 26) := by
  simp only [momentProgram, momentBeforeAdvance, momentCopyCode, embedProgram,
    moment_context_lengths.1, List.append_assoc]

theorem momentProgram_advance : momentProgram = embedProgram momentBeforeAdvance populationCacheProgram
    [.halt] (.indexAdd 11 11 10 10) := by
  simp only [momentProgram, momentAdvanceCode, embedProgram, moment_context_lengths.2.1]

theorem momentProgram_prefix (j : ℕ) (hj : j < 11) :
    momentProgram[j]? = momentPrefix[j]? := by
  rw [momentProgram_copy]
  unfold embedProgram
  rw [List.append_assoc]
  exact List.getElem?_append_left (by simpa only [moment_context_lengths.1] using hj)

theorem momentProgram_zero_literal : momentProgram[26]? = some (.literal 10 0 27) := by
  have hlen : (momentPrefix ++ momentCopyCode).length = 26 := by
    simp [moment_context_lengths.1, momentCopyCode, copyColumnProgram_length]
  have hp : momentProgram = (momentPrefix ++ momentCopyCode) ++ momentZeroLiteral ++
      (momentAdvanceCode ++ [.halt]) := by
    simp only [momentProgram, momentBeforeAdvance, List.append_assoc]
  simpa only [hlen, Nat.add_zero, momentZeroLiteral, List.getElem?_cons_zero] using
    coordinateSegment_lookup momentProgram _ _ _ hp 0 (by simp [momentZeroLiteral])

theorem momentProgram_halt : momentProgram[130]? = some .halt := by
  have hlen : (momentBeforeAdvance ++ momentAdvanceCode).length = 130 := by
    simp [moment_context_lengths.2.1, momentAdvanceCode, populationCacheProgram_length]
  simpa only [momentProgram, ← hlen] using
    instruction_at_prefix (momentBeforeAdvance ++ momentAdvanceCode) [] .halt

structure MomentLayout (m n : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℕ → ℂ)
    (memory : ℕ → ℝ) (j : ℕ) (s : MachineState) : Prop where
  dimension : s.indices 0 = m
  one : s.indices 10 = 1
  counter : s.indices 11 = j
  limit : s.indices 12 = n
  source : s.indices 13 = outerCoefficientBase m + 2 * m * j
  storedRows : ∀ i < m, ∀ r < 8,
    s.memory (8 * i + r) = (negativeMomentRows rows coeffs j i).registers r
  preserved : ∀ k, 10 * m ≤ k → s.memory k = memory k

theorem momentProgram_setup_first (s : MachineState) (m : ℕ)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) :
    execute momentProgram 5 s = some (outerSetupMid s m) := by
  have hp0 := momentProgram_prefix 0 (by omega)
  have hp1 := momentProgram_prefix 1 (by omega)
  have hp2 := momentProgram_prefix 2 (by omega)
  have hp3 := momentProgram_prefix 3 (by omega)
  have hp4 := momentProgram_prefix 4 (by omega)
  simp [execute, step, hpc, hp0, hp1, hp2, hp3, hp4, momentPrefix, hm, outerSetupMid, Nat.mul_comm]
  funext r
  simp [Function.update_apply]
  split_ifs <;> simp_all

theorem momentProgram_setup_second (s : MachineState) (m n : ℕ)
    (hm : s.indices 0 = m) (hn : s.indices 12 = n) :
    execute momentProgram 5 (outerSetupMid s m) = some (outerReady s m n) := by
  have hp5 := momentProgram_prefix 5 (by omega)
  have hp6 := momentProgram_prefix 6 (by omega)
  have hp7 := momentProgram_prefix 7 (by omega)
  have hp8 := momentProgram_prefix 8 (by omega)
  have hp9 := momentProgram_prefix 9 (by omega)
  simp [execute, step, hp5, hp6, hp7, hp8, hp9, momentPrefix, hm, hn,
    outerSetupMid, outerReady, outerCoefficientBase, outerSignBase, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  funext r
  simp [Function.update_apply]
  split_ifs <;> simp_all

theorem momentProgram_setup (s : MachineState) (m n : ℕ)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hn : s.indices 12 = n) :
    execute momentProgram 10 s = some (outerReady s m n) := by
  rw [show 10 = 5 + 5 by rfl, execute_add, momentProgram_setup_first s m hpc hm, Option.bind_some]
  exact momentProgram_setup_second s m n hm hn

theorem momentReady_layout (m n : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℕ → ℂ)
    (s : MachineState) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r) :
    MomentLayout m n rows coeffs s.memory 0 (outerReady s m n) := by
  refine ⟨by simpa [outerReady] using hm, by simp [outerReady], by simp [outerReady],
    by simpa [outerReady] using hn, by simp [outerReady], hRows, fun _ _ => rfl⟩

theorem momentProgram_body (m n : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℕ → ℂ)
    (memory : ℕ → ℝ)
    (hTable : ∀ j < n, ∀ i < m,
      memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (coeffs j i).re ∧
      memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (coeffs j i).im)
    (j : ℕ) (s : MachineState) (hj : j < n) (hLayout : MomentLayout m n rows coeffs memory j s) :
    ∃ (t : ℕ) (s' : MachineState), execute momentProgram t {s with pc := 11} = some s' ∧
      t ≤ 109 * m + 17 ∧ momentProgram[s'.pc]? = some (.indexAdd 11 11 10 10) ∧
      s'.indices 11 = j ∧ s'.indices 12 = n ∧ s'.indices 10 = 1 ∧
      MomentLayout m n rows coeffs memory (j + 1) (countedLoopBump s' 11 10 10) := by
  let source := outerCoefficientBase m + 2 * m * j
  have hsource : 10 * m ≤ source := by dsimp [source, outerCoefficientBase]; omega
  obtain ⟨tc, copied, heCopy, hpCopy, hWords, hOutside, hmCopy, hsCopy, hMetaCopy, htCopy⟩ :=
    copyColumn_in_caller_and_advance momentPrefix (momentZeroLiteral ++ momentAdvanceCode ++ [.halt]) 26
      m source {s with pc := 11} (by rw [moment_context_lengths.1]) hLayout.dimension hLayout.source hsource
  rw [← momentProgram_copy] at heCopy
  have hRows : ∀ i < m, ∀ r < 8,
      copied.memory (8 * i + r) = (negativeMomentRows rows coeffs j i).registers r := by
    intro i hi r hr
    exact (hOutside _ (Or.inl (by omega))).trans (hLayout.storedRows i hi r hr)
  have hCoeffs : ∀ i < m, copied.memory (8 * m + 2 * i) = (coeffs j i).re ∧
      copied.memory (8 * m + 2 * i + 1) = (coeffs j i).im := by
    intro i hi
    constructor
    · rw [hWords (2 * i) (by omega)]
      exact (hLayout.preserved _ (by dsimp [source, outerCoefficientBase]; omega)).trans (hTable j hj i hi).1
    · have hw : copied.memory (8 * m + 2 * i + 1) = s.memory (source + 2 * i + 1) := by
        simpa only [Nat.add_assoc] using hWords (2 * i + 1) (by omega)
      rw [hw]
      exact (hLayout.preserved _ (by dsimp [source, outerCoefficientBase]; omega)).trans (hTable j hj i hi).2
  let ready : MachineState := {copied with pc := 27, registers := Function.update copied.registers 10 0}
  have hatLiteral : momentProgram[copied.pc]? = some (.literal 10 0 27) := by
    simpa only [hpCopy] using momentProgram_zero_literal
  have heLiteral : execute momentProgram 1 copied = some ready := by
    simpa [ready] using coordinateLiteral_execution momentProgram copied 10 27 0 hatLiteral
  obtain ⟨ta, advanced, heAdvance, hatAdvance, hStored, hOutsideA, hmA, hMetaA, htA⟩ :=
    populationCache_in_caller momentBeforeAdvance [.halt] (.indexAdd 11 11 10 10)
      m (negativeMomentRows rows coeffs j) (coeffs j) 0 ready
      (by simp only [moment_context_lengths.2.1, ready]) hmCopy (by simp [ready]) hRows hCoeffs
  rw [← momentProgram_advance] at heAdvance hatAdvance
  have hMeta : ∀ r, 10 ≤ r → r ≠ 13 → advanced.indices r = s.indices r := by
    intro r hr hne
    exact (hMetaA r (by omega)).trans (hMetaCopy r (by omega) hne)
  have hOne : advanced.indices 10 = 1 := (hMeta 10 (by omega) (by omega)).trans hLayout.one
  have hCounter : advanced.indices 11 = j := (hMeta 11 (by omega) (by omega)).trans hLayout.counter
  have hLimit : advanced.indices 12 = n := (hMeta 12 (by omega) (by omega)).trans hLayout.limit
  have hSource : advanced.indices 13 = outerCoefficientBase m + 2 * m * (j + 1) := by
    rw [hMetaA 13 (by omega), hsCopy]
    dsimp [source]
    ring
  have hNext : MomentLayout m n rows coeffs memory (j + 1) (countedLoopBump advanced 11 10 10) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [countedLoopBump] using hmA
    · simpa [countedLoopBump] using hOne
    · simp [countedLoopBump, hCounter, hOne]
    · simpa [countedLoopBump] using hLimit
    · simpa [countedLoopBump] using hSource
    · simpa only [negativeMomentRows, countedLoopBump] using hStored
    · intro k hk
      exact (hOutsideA k (by omega)).trans ((hOutside k (Or.inr hk)).trans (hLayout.preserved k hk))
  refine ⟨tc + 1 + ta, advanced, ?_, by omega, hatAdvance, hCounter, hLimit, hOne, hNext⟩
  exact coordinateExecute_trans _ _ _ _ _ _ (coordinateExecute_trans _ _ _ _ _ _ heCopy heLiteral) heAdvance

theorem momentProgram_loop (m n : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℕ → ℂ)
    (memory : ℕ → ℝ)
    (hTable : ∀ j < n, ∀ i < m,
      memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (coeffs j i).re ∧
      memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (coeffs j i).im)
    (s : MachineState) (hpc : s.pc = 10) (hLayout : MomentLayout m n rows coeffs memory 0 s) :
    ∃ (t : ℕ) (s' : MachineState), execute momentProgram t s = some s' ∧ Halted momentProgram s' ∧
      MomentLayout m n rows coeffs memory n s' ∧ t ≤ n * (109 * m + 19) + 1 := by
  have hguard : momentProgram[10]? = some (.indexBranchLT 11 12 11 130) := momentProgram_prefix 10 (by omega)
  have hbody : ∀ (j : ℕ) (a : MachineState), j < n → a.pc = 10 →
      a.indices 11 = j → a.indices 12 = n → a.indices 10 = 1 → MomentLayout m n rows coeffs memory j a →
      ∃ (t : ℕ) (b : MachineState), execute momentProgram t {a with pc := 11} = some b ∧
        t ≤ 109 * m + 17 ∧ momentProgram[b.pc]? = some (.indexAdd 11 11 10 10) ∧
        b.indices 11 = j ∧ b.indices 12 = n ∧ b.indices 10 = 1 ∧
        MomentLayout m n rows coeffs memory (j + 1) (countedLoopBump b 11 10 10) := by
    intro j a hj _ _ _ _ hi
    exact momentProgram_body m n rows coeffs memory hTable j a hj hi
  obtain ⟨t, final, he, hp, hc, hl, ho, hi, ht⟩ := countedLoop_execution_at
    momentProgram 11 12 10 10 11 130 n (109 * m + 17) (by omega) (by omega) hguard
    (MomentLayout m n rows coeffs memory) hbody n 0 s (by omega) hpc hLayout.counter hLayout.limit hLayout.one hLayout
  refine ⟨t, final, he, ?_, ?_, by omega⟩
  · simpa only [Halted, hp] using momentProgram_halt
  · exact ⟨hi.dimension, hi.one, hi.counter, hi.limit, hi.source, hi.storedRows, hi.preserved⟩

set_option maxRecDepth 8192 in
theorem momentProgram_index_writes : programIndexWritesBelow momentProgram 15 := by
  unfold programIndexWritesBelow
  decide

theorem momentProgram_correct (m n : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℕ → ℂ)
    (s : MachineState) (hpc : s.pc = 0) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r)
    (hTable : ∀ j < n, ∀ i < m,
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (coeffs j i).re ∧
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (coeffs j i).im) :
    ∃ (t : ℕ) (s' : MachineState), execute momentProgram t s = some s' ∧ Halted momentProgram s' ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) = (negativeMomentRows rows coeffs n i).registers r) ∧
      (∀ k, 10 * m ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ s'.indices 11 = n ∧ s'.indices 12 = n ∧
      (∀ r, 15 ≤ r → s'.indices r = s.indices r) ∧ t ≤ n * (109 * m + 19) + 11 := by
  obtain ⟨t, final, he, hh, hi, ht⟩ := momentProgram_loop m n rows coeffs s.memory hTable
    (outerReady s m n) rfl (momentReady_layout m n rows coeffs s hm hn hRows)
  have hExec : execute momentProgram (10 + t) s = some final := by
    rw [execute_add, momentProgram_setup s m n hpc hm hn, Option.bind_some]
    exact he
  refine ⟨10 + t, final, hExec, hh, hi.storedRows, hi.preserved, hi.dimension, hi.counter, hi.limit, ?_, by omega⟩
  exact execute_keeps_large_indices momentProgram 15 (10 + t) s final momentProgram_index_writes hExec

theorem momentProgram_in_caller (before after : Program) (stop : Instruction)
    (m n : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℕ → ℂ) (s : MachineState)
    (hpc : s.pc = before.length) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r)
    (hTable : ∀ j < n, ∀ i < m,
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (coeffs j i).re ∧
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (coeffs j i).im) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (embedProgram before momentProgram after stop) t s = some s' ∧
      (embedProgram before momentProgram after stop)[s'.pc]? = some stop ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) = (negativeMomentRows rows coeffs n i).registers r) ∧
      (∀ k, 10 * m ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ s'.indices 11 = n ∧ s'.indices 12 = n ∧
      (∀ r, 15 ≤ r → s'.indices r = s.indices r) ∧ t ≤ n * (109 * m + 19) + 11 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hr, hout, hd, hc, hl, hmta, ht⟩ :=
    momentProgram_correct m n rows coeffs initial rfl hm hn hRows hTable
  have hstart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨t, relocateState before.length final, ?_, ?_, hr, hout, hd, hc, hl, hmta, ht⟩
  · simpa only [hstart] using embedProgram_execute before momentProgram after stop t initial final he
  · exact embedProgram_halt_target before momentProgram after stop final hh

noncomputable def canonicalMomentRow (weight : ℝ) (coeffs : ℕ → ℕ → ℂ) (n i : ℕ) : SignScoreRow where
  z := 0
  S := ∑ k ∈ Finset.range n, Complex.normSq (coeffs k i)
  T := ∑ k ∈ Finset.range n, (coeffs k i) ^ 2
  U := ∑ k ∈ Finset.range n, (Complex.normSq (coeffs k i)) ^ 2
  N := ∑ k ∈ Finset.range n, Complex.normSq (coeffs k i)
  weight := weight

theorem finish_negativeMomentRows (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℕ → ℂ) (n i : ℕ) :
    finishCacheRow (negativeMomentRows (fun k => zeroCacheRow (rows k)) coeffs n i) =
      canonicalMomentRow (rows i).weight coeffs n i := by
  have hfixed := negativeMomentRows_fixed (fun k => zeroCacheRow (rows k)) coeffs n i
  have hS := negativeMomentRows_S (fun k => zeroCacheRow (rows k)) coeffs n i
  have hT := negativeMomentRows_T (fun k => zeroCacheRow (rows k)) coeffs n i
  have hU := negativeMomentRows_U (fun k => zeroCacheRow (rows k)) coeffs n i
  cases hrow : negativeMomentRows (fun k => zeroCacheRow (rows k)) coeffs n i with
  | mk z S T U N weight =>
    rw [hrow] at hfixed hS hT hU
    simp only [zeroCacheRow] at hfixed hS hT hU
    simp [finishCacheRow, canonicalMomentRow, hfixed.1, hfixed.2.2, hS, hT, hU]

theorem canonicalMomentRow_normalizer_pos (weight : ℝ) (coeffs : ℕ → ℕ → ℂ) (n i : ℕ)
    (hEnergy : 0 < ∑ k ∈ Finset.range n, Complex.normSq (coeffs k i)) :
    0 < (canonicalMomentRow weight coeffs n i).N := hEnergy

#print axioms momentProgram_body
#print axioms momentProgram_loop
#print axioms momentProgram_correct
#print axioms momentProgram_in_caller
#print axioms momentProgram_index_writes
#print axioms finish_negativeMomentRows

/-! Rank-one determinant identity and affine characteristic polynomial pencil. -/

open scoped BigOperators

/-- The conjugate-row convention in the manuscript agrees with the rectangular
matrix representation used by Mathlib's matrix determinant lemma. -/
theorem outerProduct_eq_replicates {n : ℕ} (u v : Fin n → ℂ) :
    outerProduct u v = Matrix.replicateCol Unit u * Matrix.replicateRow Unit (fun i => star (v i)) := by
  ext i j
  simp [outerProduct, Matrix.mul_apply, Matrix.replicateCol, Matrix.replicateRow]

theorem det_one_add_outerProduct {n : ℕ} (u v : Fin n → ℂ) :
    Matrix.det (1 + outerProduct u v) = 1 + ∑ i, star (v i) * u i := by
  rw [outerProduct_eq_replicates]
  exact Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit) u (fun i => star (v i))

/-- At an invertible base matrix this is the exact rank-one determinant identity,
with conjugation on v and the actual nonsingular matrix inverse. -/
theorem det_add_outerProduct {n : ℕ} (M : CMatrix n) (hM : IsUnit M.det) (u v : Fin n → ℂ) :
    Matrix.det (M + outerProduct u v) =
      M.det * (1 + ∑ i, star (v i) * (Matrix.mulVec M⁻¹ u) i) := by
  rw [outerProduct_eq_replicates,
    Matrix.det_add_replicateCol_mul_replicateRow (ι := Unit) hM]
  congr 1
  simp [Matrix.det_unique, Matrix.mul_apply, Matrix.replicateCol, Matrix.replicateRow,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem det_sub_smul_outerProduct {n : ℕ} (M : CMatrix n) (hM : IsUnit M.det)
    (u v : Fin n → ℂ) (t : ℂ) :
    Matrix.det (M - t • outerProduct u v) =
      M.det * (1 - t * ∑ i, star (v i) * (Matrix.mulVec M⁻¹ u) i) := by
  have hUpdate : M - t • outerProduct u v = M + outerProduct ((-t) • u) v := by
    ext i j
    simp [outerProduct, sub_eq_add_neg, mul_assoc]
  rw [hUpdate, det_add_outerProduct M hM]
  rw [Matrix.mulVec_smul]
  simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm, sub_eq_add_neg]

/-- The evaluated characteristic pencil at every non-eigenvalue of B. -/
theorem charpoly_rankOne_evaluated {n : ℕ} (B : CMatrix n) (u v : Fin n → ℂ) (t z : ℂ)
    (hz : B.charpoly.eval z ≠ 0) :
    (B + t • outerProduct u v).charpoly.eval z = B.charpoly.eval z *
      (1 - t * ∑ i, star (v i) * (Matrix.mulVec (Matrix.scalar (Fin n) z - B)⁻¹ u) i) := by
  have hUnit : IsUnit (Matrix.scalar (Fin n) z - B).det := by
    apply isUnit_iff_ne_zero.mpr
    simpa only [Matrix.eval_charpoly] using hz
  simpa only [Matrix.eval_charpoly, sub_add_eq_sub_sub] using
    det_sub_smul_outerProduct (Matrix.scalar (Fin n) z - B) hUnit u v t

/-- This q is a polynomial, independent of t, with the manuscript sign p-tq. -/
noncomputable def rankOnePencilCoefficient {n : ℕ} (B : CMatrix n) (u v : Fin n → ℂ) : Polynomial ℂ :=
  B.charpoly - (B + outerProduct u v).charpoly

theorem charpoly_rankOne_affine {n : ℕ} (B : CMatrix n) (u v : Fin n → ℂ) (t : ℂ) :
    (B + t • outerProduct u v).charpoly = B.charpoly - Polynomial.C t * rankOnePencilCoefficient B u v := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hInfinite : Set.Infinite {z : ℂ | B.charpoly.eval z ≠ 0} := by
    apply (Polynomial.finite_setOfPred_isRoot B.charpoly_monic.ne_zero).infinite_compl.mono
    intro z hz
    exact hz
  apply hInfinite.mono
  intro z hz
  change (B + t • outerProduct u v).charpoly.eval z = _
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, rankOnePencilCoefficient]
  have hOne := charpoly_rankOne_evaluated B u v 1 z hz
  simp only [one_smul, one_mul] at hOne
  rw [charpoly_rankOne_evaluated B u v t z hz, hOne]
  ring

theorem rankOnePencilCoefficient_degree {n : ℕ} (B : CMatrix n) (u v : Fin n → ℂ) :
    (rankOnePencilCoefficient B u v).degree < (n : WithBot ℕ) := by
  have hDegree := Polynomial.degree_sub_lt_left
    (B.charpoly_degree_eq_dim.trans (B + outerProduct u v).charpoly_degree_eq_dim.symm)
    B.charpoly_monic.ne_zero
    (B.charpoly_monic.leadingCoeff.trans (B + outerProduct u v).charpoly_monic.leadingCoeff.symm)
  simpa only [rankOnePencilCoefficient, Matrix.charpoly_degree_eq_dim, Fintype.card_fin] using hDegree

theorem rankOnePencilCoefficient_natDegree {n : ℕ} (hn : 1 ≤ n) (B : CMatrix n) (u v : Fin n → ℂ) :
    (rankOnePencilCoefficient B u v).natDegree < n := by
  by_cases hq : rankOnePencilCoefficient B u v = 0
  · simp [hq]
    omega
  · exact (Polynomial.natDegree_lt_iff_degree_lt hq).mpr (rankOnePencilCoefficient_degree B u v)

/-! Complete cache initialization and the initialized one-pass sign selector. -/

open scoped BigOperators

def initialiseZeroCode : Program :=
  (assignmentPopulationProgram zeroCacheAssignments).map (relocateInstruction 0 (coordinateJump 54))

def initialiseMomentCode : Program := momentProgram.map (relocateInstruction 54 (coordinateJump 185))

def initialiseFinishCode : Program :=
  (assignmentPopulationProgram finishCacheAssignments).map (relocateInstruction 185 .halt)

/-- A complete initializer, not an oracle: zero, accumulate every stored complex
column with sign0, negate the completed moments and set the original energy. -/
def initialiseCacheProgram : Program := initialiseZeroCode ++ initialiseMomentCode ++ initialiseFinishCode

theorem initialiseCache_context_lengths :
    initialiseZeroCode.length = 54 ∧ (initialiseZeroCode ++ initialiseMomentCode).length = 185 ∧
    initialiseCacheProgram.length = 243 := by
  simp [initialiseZeroCode, initialiseMomentCode, initialiseFinishCode, initialiseCacheProgram,
    assignmentPopulationProgram_length, zeroCacheAssignments_work, finishCacheAssignments_work,
    moment_context_lengths.2.2]

theorem initialiseCacheProgram_zero :
    initialiseCacheProgram = embedProgram [] (assignmentPopulationProgram zeroCacheAssignments)
      (initialiseMomentCode ++ initialiseFinishCode) (coordinateJump 54) := by
  simp only [initialiseCacheProgram, initialiseZeroCode, embedProgram, List.length_nil,
    List.nil_append, List.append_assoc]

theorem initialiseCacheProgram_moments :
    initialiseCacheProgram = embedProgram initialiseZeroCode momentProgram initialiseFinishCode (coordinateJump 185) := by
  simp only [initialiseCacheProgram, initialiseMomentCode, embedProgram, initialiseCache_context_lengths.1]

theorem initialiseCacheProgram_finish :
    initialiseCacheProgram = embedProgram (initialiseZeroCode ++ initialiseMomentCode)
      (assignmentPopulationProgram finishCacheAssignments) [] .halt := by
  simp only [initialiseCacheProgram, initialiseFinishCode, embedProgram,
    initialiseCache_context_lengths.2.1, List.append_nil]

noncomputable def memoryScoreRow (memory : ℕ → ℝ) (i : ℕ) : SignScoreRow where
  z := ⟨memory (8 * i), memory (8 * i + 1)⟩
  S := memory (8 * i + 2)
  T := ⟨memory (8 * i + 3), memory (8 * i + 4)⟩
  U := memory (8 * i + 5)
  N := memory (8 * i + 6)
  weight := memory (8 * i + 7)

theorem memoryScoreRow_registers (memory : ℕ → ℝ) (i r : ℕ) (hr : r < 8) :
    (memoryScoreRow memory i).registers r = memory (8 * i + r) := by
  interval_cases r <;> rfl

/-- The caller supplies only original coefficients and weight words. Old cache
moments may contain arbitrary values; the program computes the actual initial
moments and fixed normalizers, with every subroutine continuation charged. -/
theorem initialiseCacheProgram_correct (m n : ℕ) (weights : ℕ → ℝ) (coeffs : ℕ → ℕ → ℂ)
    (s : MachineState) (hpc : s.pc = 0) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hWeights : ∀ i < m, s.memory (8 * i + 7) = weights i)
    (hTable : ∀ j < n, ∀ i < m,
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (coeffs j i).re ∧
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (coeffs j i).im) :
    ∃ (t : ℕ) (s' : MachineState),
      execute initialiseCacheProgram t s = some s' ∧ Halted initialiseCacheProgram s' ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) = (canonicalMomentRow (weights i) coeffs n i).registers r) ∧
      (∀ k, 10 * m ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ s'.indices 11 = n ∧ s'.indices 12 = n ∧
      (∀ r, 15 ≤ r → s'.indices r = s.indices r) ∧
      t ≤ n * (109 * m + 19) + 102 * m + 23 := by
  let rows := memoryScoreRow s.memory
  have hRows : ∀ i < m, ∀ r < 8, s.memory (8 * i + r) = (rows i).registers r := by
    intro i _ r hr
    exact (memoryScoreRow_registers s.memory i r hr).symm
  obtain ⟨tz, zeroed, heZero, hatZero, hZeroRows, hZeroOutside, hmZero, hMetaZero, htZero⟩ :=
    zeroCachePopulation_in_caller [] (initialiseMomentCode ++ initialiseFinishCode) (coordinateJump 54)
      m rows s hpc hm hRows
  rw [← initialiseCacheProgram_zero] at heZero hatZero
  let afterZero : MachineState := {zeroed with pc := 54}
  have heJumpZero : execute initialiseCacheProgram 1 zeroed = some afterZero :=
    coordinateJump_execution initialiseCacheProgram zeroed 54 hatZero
  have hnZero : afterZero.indices 12 = n := (hMetaZero 12 (by omega)).trans hn
  have hZeroTable : ∀ j < n, ∀ i < m,
      afterZero.memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (coeffs j i).re ∧
      afterZero.memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (coeffs j i).im := by
    intro j hj i hi
    constructor
    · exact (hZeroOutside _ (by dsimp [outerCoefficientBase]; omega)).trans (hTable j hj i hi).1
    · exact (hZeroOutside _ (by dsimp [outerCoefficientBase]; omega)).trans (hTable j hj i hi).2
  obtain ⟨ta, accumulated, heAccumulate, hatAccumulate, hAccumulatedRows, hAccumulatedOutside,
      hmAccumulated, hCountAccumulated, hLimitAccumulated, hMetaAccumulated, htAccumulate⟩ :=
    momentProgram_in_caller initialiseZeroCode initialiseFinishCode (coordinateJump 185)
      m n (fun i => zeroCacheRow (rows i)) coeffs afterZero
      (by rw [initialiseCache_context_lengths.1]) hmZero hnZero hZeroRows hZeroTable
  rw [← initialiseCacheProgram_moments] at heAccumulate hatAccumulate
  let afterAccumulate : MachineState := {accumulated with pc := 185}
  have heJumpAccumulate : execute initialiseCacheProgram 1 accumulated = some afterAccumulate :=
    coordinateJump_execution initialiseCacheProgram accumulated 185 hatAccumulate
  obtain ⟨tf, final, heFinish, hatFinish, hFinishedRows, hFinishedOutside, hmFinished, hMetaFinish, htFinish⟩ :=
    finishCachePopulation_in_caller (initialiseZeroCode ++ initialiseMomentCode) [] .halt
      m (negativeMomentRows (fun i => zeroCacheRow (rows i)) coeffs n) afterAccumulate
      (by rw [initialiseCache_context_lengths.2.1]) hmAccumulated hAccumulatedRows
  rw [← initialiseCacheProgram_finish] at heFinish hatFinish
  have heAll : execute initialiseCacheProgram (tz + 1 + ta + 1 + tf) s = some final :=
    coordinateExecute_trans _ _ _ _ _ _
      (coordinateExecute_trans _ _ _ _ _ _
        (coordinateExecute_trans _ _ _ _ _ _
          (coordinateExecute_trans _ _ _ _ _ _ heZero heJumpZero) heAccumulate) heJumpAccumulate) heFinish
  refine ⟨tz + 1 + ta + 1 + tf, final, heAll, hatFinish, ?_, ?_, hmFinished, ?_, ?_, ?_, by omega⟩
  · intro i hi r hr
    rw [hFinishedRows i hi r hr, finish_negativeMomentRows]
    have hWeight : (rows i).weight = weights i := hWeights i hi
    rw [hWeight]
  · intro k hk
    exact (hFinishedOutside k (by omega)).trans ((hAccumulatedOutside k hk).trans (hZeroOutside k (by omega)))
  · exact (hMetaFinish 11 (by omega)).trans hCountAccumulated
  · exact (hMetaFinish 12 (by omega)).trans hLimitAccumulated
  · intro r hr
    exact (hMetaFinish r (by omega)).trans ((hMetaAccumulated r hr).trans (hMetaZero r (by omega)))

theorem initialiseCache_instruction_bound (m n t : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ht : t ≤ n * (109 * m + 19) + 102 * m + 23) : t ≤ 253 * n * m := by
  have hmn1 : n ≤ n * m := by nlinarith
  have hmn2 : m ≤ n * m := by nlinarith
  have hmn3 : 1 ≤ n * m := by nlinarith
  nlinarith

theorem initialiseCache_in_caller (before after : Program) (stop : Instruction)
    (m n : ℕ) (weights : ℕ → ℝ) (coeffs : ℕ → ℕ → ℂ) (s : MachineState)
    (hpc : s.pc = before.length) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hWeights : ∀ i < m, s.memory (8 * i + 7) = weights i)
    (hTable : ∀ j < n, ∀ i < m,
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (coeffs j i).re ∧
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (coeffs j i).im) :
    ∃ (t : ℕ) (s' : MachineState),
      execute (embedProgram before initialiseCacheProgram after stop) t s = some s' ∧
      (embedProgram before initialiseCacheProgram after stop)[s'.pc]? = some stop ∧
      (∀ i < m, ∀ r < 8, s'.memory (8 * i + r) = (canonicalMomentRow (weights i) coeffs n i).registers r) ∧
      (∀ k, 10 * m ≤ k → s'.memory k = s.memory k) ∧
      s'.indices 0 = m ∧ s'.indices 11 = n ∧ s'.indices 12 = n ∧
      (∀ r, 15 ≤ r → s'.indices r = s.indices r) ∧
      t ≤ n * (109 * m + 19) + 102 * m + 23 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hStored, hOutside, hDimension, hCount, hLimit, hMeta, ht⟩ :=
    initialiseCacheProgram_correct m n weights coeffs initial rfl hm hn hWeights hTable
  have hstart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨t, relocateState before.length final, ?_, ?_, hStored, hOutside, hDimension, hCount, hLimit, hMeta, ht⟩
  · simpa only [hstart] using embedProgram_execute before initialiseCacheProgram after stop t initial final he
  · exact embedProgram_halt_target before initialiseCacheProgram after stop final hh

theorem canonicalMomentRows_retentionData (m n : ℕ) (weights : ℕ → ℝ) (coeffs : ℕ → ℕ → ℂ)
    (hWeights : ∀ i < m, 0 ≤ weights i)
    (hEnergy : ∀ i < m, 0 < ∑ j ∈ Finset.range n, Complex.normSq (coeffs j i)) :
    OuterRetentionData m n (fun i => canonicalMomentRow (weights i) coeffs n i) coeffs := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hEnergy, hWeights⟩

def initialisedSignsPrefix : Program :=
  initialiseCacheProgram.map (relocateInstruction 0 (coordinateJump 243))

/-- One fixed initialized sign selector: coefficient/weight inputs suffice.
All cached moments and original normalizers are computed by this program. -/
def initialisedSignsProgram : Program := initialisedSignsPrefix ++
  outerSignsProgram.map (relocateInstruction 243 .halt)

theorem initialisedSigns_context_lengths : initialisedSignsPrefix.length = 243 ∧ initialisedSignsProgram.length = 677 := by
  simp [initialisedSignsPrefix, initialisedSignsProgram, initialiseCache_context_lengths.2.2, outer_context_lengths.2.2]

theorem initialisedSignsProgram_initialise :
    initialisedSignsProgram = embedProgram [] initialiseCacheProgram
      (outerSignsProgram.map (relocateInstruction 243 .halt)) (coordinateJump 243) := by
  simp only [initialisedSignsProgram, initialisedSignsPrefix, embedProgram, List.length_nil, List.nil_append]

theorem initialisedSignsProgram_select :
    initialisedSignsProgram = embedProgram initialisedSignsPrefix outerSignsProgram [] .halt := by
  simp only [initialisedSignsProgram, embedProgram, initialisedSigns_context_lengths.1, List.append_nil]

theorem initialisedSignsProgram_correct (m n : ℕ) (weights : ℕ → ℝ) (coeffs : ℕ → ℕ → ℂ)
    (s : MachineState) (hpc : s.pc = 0) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hWeights : ∀ i < m, s.memory (8 * i + 7) = weights i)
    (hWeightNonneg : ∀ i < m, 0 ≤ weights i)
    (hEnergy : ∀ i < m, 0 < ∑ j ∈ Finset.range n, Complex.normSq (coeffs j i))
    (hTable : ∀ j < n, ∀ i < m,
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (coeffs j i).re ∧
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (coeffs j i).im) :
    ∃ (t : ℕ) (final : MachineState),
      execute initialisedSignsProgram t s = some final ∧ Halted initialisedSignsProgram final ∧
      (∀ i < m, ∀ r < 8, final.memory (8 * i + r) =
        (outerRows m (fun k => canonicalMomentRow (weights k) coeffs n k) coeffs n i).registers r) ∧
      (∀ j < n, final.memory (outerSignBase m n + j) = 1 ∨ final.memory (outerSignBase m n + j) = -1) ∧
      (∀ i < m, (outerRows m (fun k => canonicalMomentRow (weights k) coeffs n k) coeffs n i).z =
        ∑ j ∈ Finset.range n, (final.memory (outerSignBase m n + j) : ℂ) * coeffs j i) ∧
      (∑ i ∈ Finset.range m, weights i) / 5 ≤
        (∑ i ∈ Finset.range m, if (∑ j ∈ Finset.range n, Complex.normSq (coeffs j i)) ≤
          4 * Complex.normSq (∑ j ∈ Finset.range n, (final.memory (outerSignBase m n + j) : ℂ) * coeffs j i)
          then weights i else 0) ∧
      (∀ k, outerCoefficientBase m ≤ k → k < outerSignBase m n → final.memory k = s.memory k) ∧
      (∀ k, outerSignBase m n + n ≤ k → final.memory k = s.memory k) ∧
      final.indices 0 = m ∧ final.indices 12 = n ∧
      (∀ r, 15 ≤ r → final.indices r = s.indices r) ∧
      t ≤ n * (480 * m + 81) + 102 * m + 35 := by
  let rows := fun i => canonicalMomentRow (weights i) coeffs n i
  have hData : OuterRetentionData m n rows coeffs := canonicalMomentRows_retentionData m n weights coeffs hWeightNonneg hEnergy
  obtain ⟨ti, initialized, heInit, hatInit, hInitialRows, hInitialOutside, hmInit, hCountInit, hnInit, hMetaInit, htInit⟩ :=
    initialiseCache_in_caller [] (outerSignsProgram.map (relocateInstruction 243 .halt)) (coordinateJump 243)
      m n weights coeffs s hpc hm hn hWeights hTable
  rw [← initialisedSignsProgram_initialise] at heInit hatInit
  let ready : MachineState := {initialized with pc := 243}
  have heJump : execute initialisedSignsProgram 1 initialized = some ready :=
    coordinateJump_execution initialisedSignsProgram initialized 243 hatInit
  have hPreparedTable : ∀ j < n, ∀ i < m,
      ready.memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (coeffs j i).re ∧
      ready.memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (coeffs j i).im := by
    intro j hj i hi
    constructor
    · exact (hInitialOutside _ (by dsimp [outerCoefficientBase]; omega)).trans (hTable j hj i hi).1
    · exact (hInitialOutside _ (by dsimp [outerCoefficientBase]; omega)).trans (hTable j hj i hi).2
  obtain ⟨ts, final, heSelect, hatSelect, hFinalRows, hSigns, hOriginal, hTail,
      hDimension, hCount, hLimit, hMeta, hGain, htSelect⟩ :=
    outerSigns_in_caller initialisedSignsPrefix [] .halt m n rows coeffs ready
      (by rw [initialisedSigns_context_lengths.1]) hmInit hnInit
      (fun i hi => (hData.N_pos i hi).ne') hInitialRows hPreparedTable
  rw [← initialisedSignsProgram_select] at heSelect hatSelect
  have hActualSigns : ∀ j < n, final.memory (outerSignBase m n + j) = 1 ∨
      final.memory (outerSignBase m n + j) = -1 := by
    intro j hj
    rw [hSigns j hj]
    exact outerSign_is_sign m rows coeffs j
  have hSigned : ∀ i < m, (outerRows m rows coeffs n i).z =
      ∑ j ∈ Finset.range n, (final.memory (outerSignBase m n + j) : ℂ) * coeffs j i := by
    intro i hi
    rw [outerRetention_z_signed m rows coeffs n i (hData.z_zero i hi)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hSigns j (Finset.mem_range.mp hj)]
  refine ⟨ti + 1 + ts, final, ?_, hatSelect, hFinalRows, hActualSigns, hSigned, ?_, ?_, ?_,
    hDimension, hLimit, ?_, by nlinarith⟩
  · exact coordinateExecute_trans _ _ _ _ _ _ (coordinateExecute_trans _ _ _ _ _ _ heInit heJump) heSelect
  · have hRetained := outerRetention_weighted_mass m n rows coeffs hData
    have hSame : (∑ i ∈ Finset.range m, if (rows i).N ≤ 4 * Complex.normSq (outerRows m rows coeffs n i).z
        then (rows i).weight else 0) =
        ∑ i ∈ Finset.range m, if (∑ j ∈ Finset.range n, Complex.normSq (coeffs j i)) ≤
          4 * Complex.normSq (∑ j ∈ Finset.range n, (final.memory (outerSignBase m n + j) : ℂ) * coeffs j i)
          then weights i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hSigned i (Finset.mem_range.mp hi)]
      rfl
    rw [hSame] at hRetained
    simpa only [rows, canonicalMomentRow] using hRetained
  · intro k hk hlt
    exact (hOriginal k hk hlt).trans (hInitialOutside k (by dsimp [outerCoefficientBase] at hk; omega))
  · intro k hk
    exact (hTail k hk).trans (hInitialOutside k (by dsimp [outerSignBase, outerCoefficientBase] at hk; omega))
  · intro r hr
    exact (hMeta r hr).trans (hMetaInit r hr)

theorem initialisedSigns_instruction_bound (m n t : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ht : t ≤ n * (480 * m + 81) + 102 * m + 35) : t ≤ 698 * n * m := by
  have hmn1 : n ≤ n * m := by nlinarith
  have hmn2 : m ≤ n * m := by nlinarith
  have hmn3 : 1 ≤ n * m := by nlinarith
  nlinarith

theorem initialisedSigns_in_caller (before after : Program) (stop : Instruction)
    (m n : ℕ) (weights : ℕ → ℝ) (coeffs : ℕ → ℕ → ℂ) (s : MachineState)
    (hpc : s.pc = before.length) (hm : s.indices 0 = m) (hn : s.indices 12 = n)
    (hWeights : ∀ i < m, s.memory (8 * i + 7) = weights i)
    (hWeightNonneg : ∀ i < m, 0 ≤ weights i)
    (hEnergy : ∀ i < m, 0 < ∑ j ∈ Finset.range n, Complex.normSq (coeffs j i))
    (hTable : ∀ j < n, ∀ i < m,
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i) = (coeffs j i).re ∧
      s.memory (outerCoefficientBase m + 2 * m * j + 2 * i + 1) = (coeffs j i).im) :
    ∃ (t : ℕ) (final : MachineState),
      execute (embedProgram before initialisedSignsProgram after stop) t s = some final ∧
      (embedProgram before initialisedSignsProgram after stop)[final.pc]? = some stop ∧
      (∀ i < m, ∀ r < 8, final.memory (8 * i + r) =
        (outerRows m (fun k => canonicalMomentRow (weights k) coeffs n k) coeffs n i).registers r) ∧
      (∀ j < n, final.memory (outerSignBase m n + j) = 1 ∨ final.memory (outerSignBase m n + j) = -1) ∧
      (∀ i < m, (outerRows m (fun k => canonicalMomentRow (weights k) coeffs n k) coeffs n i).z =
        ∑ j ∈ Finset.range n, (final.memory (outerSignBase m n + j) : ℂ) * coeffs j i) ∧
      (∑ i ∈ Finset.range m, weights i) / 5 ≤
        (∑ i ∈ Finset.range m, if (∑ j ∈ Finset.range n, Complex.normSq (coeffs j i)) ≤
          4 * Complex.normSq (∑ j ∈ Finset.range n, (final.memory (outerSignBase m n + j) : ℂ) * coeffs j i)
          then weights i else 0) ∧
      (∀ k, outerCoefficientBase m ≤ k → k < outerSignBase m n → final.memory k = s.memory k) ∧
      (∀ k, outerSignBase m n + n ≤ k → final.memory k = s.memory k) ∧
      final.indices 0 = m ∧ final.indices 12 = n ∧
      (∀ r, 15 ≤ r → final.indices r = s.indices r) ∧
      t ≤ n * (480 * m + 81) + 102 * m + 35 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hStored, hSigns, hSigned, hMass, hOriginal, hTail, hDimension, hLimit, hMeta, ht⟩ :=
    initialisedSignsProgram_correct m n weights coeffs initial rfl hm hn hWeights hWeightNonneg hEnergy hTable
  have hstart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨t, relocateState before.length final, ?_, ?_, hStored, hSigns, hSigned, hMass,
    hOriginal, hTail, hDimension, hLimit, hMeta, ht⟩
  · simpa only [hstart] using embedProgram_execute before initialisedSignsProgram after stop t initial final he
  · exact embedProgram_halt_target before initialisedSignsProgram after stop final hh

/-! Exact retained-weight masking and two-pass one-twenty-fifth combination. -/

open scoped BigOperators

theorem outerRows_weight (m : ℕ) (rows : ℕ → SignScoreRow) (coeffs : ℕ → ℕ → ℂ) (j i : ℕ) :
    (outerRows m rows coeffs j i).weight = (rows i).weight := by
  rw [outerRetention_rows_coherent, signFoldRows_weight]

theorem maskCacheRow_weight_retained (row : SignScoreRow) :
    (maskCacheRow row).weight = if row.N ≤ 4 * Complex.normSq row.z then row.weight else 0 := by
  by_cases h : row.N ≤ 4 * Complex.normSq row.z
  · simp [maskCacheRow, h, not_lt_of_ge h]
  · simp [maskCacheRow, h, lt_of_not_ge h]

theorem maskCacheRow_weight_nonneg (row : SignScoreRow) (h : 0 ≤ row.weight) :
    0 ≤ (maskCacheRow row).weight := by
  rw [maskCacheRow_weight_retained]
  split <;> positivity

theorem masked_canonical_chosen_weight (m n i : ℕ) (weights : ℕ → ℝ) (coeffs : ℕ → ℕ → ℂ) :
    (maskCacheRow (outerRows m (fun k => canonicalMomentRow (weights k) coeffs n k) coeffs n i)).weight =
      if (∑ j ∈ Finset.range n, Complex.normSq (coeffs j i)) ≤
        4 * Complex.normSq (outerRows m (fun k => canonicalMomentRow (weights k) coeffs n k) coeffs n i).z
      then weights i else 0 := by
  rw [maskCacheRow_weight_retained, outerRows_normalizer, outerRows_weight]
  rfl

/-- The deterministic two-pass bookkeeping: each pass retains one fifth of its
supplied weight, and the second weight is the actual first-pass mask. -/
theorem two_pass_retained_weight {ι : Type*} [Fintype ι] (weights : ι → ℝ)
    (leftGood rightGood : ι → Prop) [DecidablePred leftGood] [DecidablePred rightGood]
    (hLeft : (∑ i, weights i) / 5 ≤ ∑ i, if leftGood i then weights i else 0)
    (hRight : (∑ i, if leftGood i then weights i else 0) / 5 ≤
      ∑ i, if rightGood i then (if leftGood i then weights i else 0) else 0) :
    (∑ i, weights i) / 25 ≤ ∑ i, if leftGood i ∧ rightGood i then weights i else 0 := by
  have hSame : (∑ i, if rightGood i then (if leftGood i then weights i else 0) else 0) =
      ∑ i, if leftGood i ∧ rightGood i then weights i else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hL : leftGood i <;> by_cases hR : rightGood i <;> simp [hL, hR]
  rw [hSame] at hRight
  linarith

/-! Actual stored real direction normalization and charged denominator wrappers. -/

open scoped BigOperators

def directionNormalizeProgram : Program := [
  .indexLiteral 1 0 1,
  .indexLiteral 2 1 2,
  .indexLiteral 6 0 3,
  .indexAdd 3 15 6 4,
  .indexAdd 5 16 6 5,
  .indexToReal 9 17 6,
  .indexBranchLT 1 0 7 13,
  .read 8 3 8,
  .div 8 8 9 9,
  .write 5 8 10,
  .indexAdd 3 3 2 11,
  .indexAdd 5 5 2 12,
  .indexAdd 1 1 2 6,
  .halt]

theorem directionNormalizeProgram_length : directionNormalizeProgram.length = 14 := by rfl

noncomputable def directionNormalizeRound (s : MachineState) (v : ℝ) (D : ℕ) : MachineState :=
  {s with
    pc := 12
    registers := Function.update s.registers 8 (v / (D : ℝ))
    indices := Function.update (Function.update s.indices 3 (s.indices 3 + 1)) 5 (s.indices 5 + 1)
    memory := Function.update s.memory (s.indices 5) (v / (D : ℝ))}

theorem directionNormalizeProgram_body (s : MachineState) (v : ℝ) (D : ℕ)
    (hpc : s.pc = 7) (h1 : s.indices 2 = 1) (hD : 0 < D)
    (hDenom : s.registers 9 = (D : ℝ)) (hv : s.memory (s.indices 3) = v) :
    execute directionNormalizeProgram 5 s = some (directionNormalizeRound s v D) := by
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  simp [execute, step, directionNormalizeProgram, hpc, h1, hDenom, hv, hDne, directionNormalizeRound]

noncomputable def directionNormalizeInvariant (source destination D : ℕ)
    (memory registers : ℕ → ℝ) (j : ℕ) (s : MachineState) : Prop :=
  s.indices 3 = source + j ∧ s.indices 5 = destination + j ∧ s.registers 9 = (D : ℝ) ∧
    s.memory = memoryBlockWrite memory destination j (fun r => memory (source + r) / (D : ℝ)) ∧
    (∀ r, r ≠ 8 → r ≠ 9 → s.registers r = registers r)

theorem directionNormalizeProgram_loop (count source destination D : ℕ)
    (memory registers : ℕ → ℝ) (hD : 0 < D)
    (hSeparate : destination + count ≤ source ∨ source + count ≤ destination)
    (s : MachineState) (hpc : s.pc = 6) (hzero : s.indices 1 = 0)
    (hCount : s.indices 0 = count) (h1 : s.indices 2 = 1)
    (hInv : directionNormalizeInvariant source destination D memory registers 0 s) :
    ∃ (t : ℕ) (final : MachineState),
      execute directionNormalizeProgram t s = some final ∧ Halted directionNormalizeProgram final ∧
      final.memory = memoryBlockWrite memory destination count (fun r => memory (source + r) / (D : ℝ)) ∧
      final.registers 9 = (D : ℝ) ∧
      (∀ r, r ≠ 8 → r ≠ 9 → final.registers r = registers r) ∧ t ≤ 7 * count + 1 := by
  have hguard : directionNormalizeProgram[6]? = some (.indexBranchLT 1 0 7 13) := rfl
  have hinc : directionNormalizeProgram[12]? = some (.indexAdd 1 1 2 6) := rfl
  have hbody : ∀ (j : ℕ) (a : MachineState), j < count → a.pc = 6 →
      a.indices 1 = j → a.indices 0 = count → a.indices 2 = 1 →
      directionNormalizeInvariant source destination D memory registers j a →
      ∃ (t : ℕ) (b : MachineState), execute directionNormalizeProgram t {a with pc := 7} = some b ∧
        t ≤ 5 ∧ b.pc = 12 ∧ b.indices 1 = j ∧ b.indices 0 = count ∧ b.indices 2 = 1 ∧
        directionNormalizeInvariant source destination D memory registers (j + 1) (countedLoopBump b 1 2 6) := by
    intro j a hj _ hCounter hCountA hOne hi
    rcases hi with ⟨hSource, hDestination, hDenom, hMemory, hRegisters⟩
    have hv : a.memory (a.indices 3) = memory (source + j) := by
      rw [hSource, hMemory]
      exact memoryBlockWrite_outside memory destination j (fun r => memory (source + r) / (D : ℝ))
        (source + j) (by omega)
    let b := directionNormalizeRound {a with pc := 7} (memory (source + j)) D
    have he := directionNormalizeProgram_body {a with pc := 7} _ D rfl hOne hD hDenom hv
    refine ⟨5, b, he, le_rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simpa [b, directionNormalizeRound] using hCounter
    · simpa [b, directionNormalizeRound] using hCountA
    · simpa [b, directionNormalizeRound] using hOne
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [b, directionNormalizeRound, countedLoopBump, hSource, Nat.add_assoc]
      · simp [b, directionNormalizeRound, countedLoopBump, hDestination, Nat.add_assoc]
      · simpa [b, directionNormalizeRound, countedLoopBump] using hDenom
      · change Function.update a.memory (a.indices 5) (memory (source + j) / (D : ℝ)) = _
        rw [hMemory, hDestination, memoryBlockWrite_succ]
      · intro r hr8 hr9
        simpa [b, directionNormalizeRound, countedLoopBump, hr8] using hRegisters r hr8 hr9
  obtain ⟨t, final, he, hp, hc, hl, ho, hi, ht⟩ := countedLoop_execution directionNormalizeProgram
    1 0 2 6 7 12 13 count 5 (by omega) (by omega) hguard hinc
    (directionNormalizeInvariant source destination D memory registers) hbody count 0 s (by omega)
    hpc hzero hCount h1 hInv
  rcases hi with ⟨hSource, hDestination, hDenom, hMemory, hRegisters⟩
  exact ⟨t, final, he, by simp [Halted, hp, directionNormalizeProgram],
    hMemory, hDenom, hRegisters, by omega⟩

noncomputable def directionNormalizeReady (s : MachineState) (source destination D : ℕ) : MachineState :=
  {copyWordsReady s source destination with pc := 6, registers := Function.update s.registers 9 (D : ℝ)}

theorem directionNormalizeProgram_setup (s : MachineState) (source destination D : ℕ)
    (hpc : s.pc = 0) (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination)
    (hDenom : s.indices 17 = D) :
    execute directionNormalizeProgram 6 s = some (directionNormalizeReady s source destination D) := by
  simp [execute, step, directionNormalizeProgram, hpc, hSource, hDestination, hDenom,
    directionNormalizeReady, copyWordsReady]

theorem directionNormalizeProgram_keeps_count : programKeepsIndex directionNormalizeProgram 0 := by
  unfold programKeepsIndex
  decide

theorem directionNormalizeProgram_index_writes : programIndexWritesBelow directionNormalizeProgram 7 := by
  unfold programIndexWritesBelow
  decide

/-- Actual word-array normalization with one guarded division per output.
All source words, caller indices and every real register other than 8,9 are framed. -/
theorem directionNormalizeProgram_correct (count source destination D : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = count)
    (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination)
    (hDenom : s.indices 17 = D) (hD : 0 < D)
    (hSeparate : destination + count ≤ source ∨ source + count ≤ destination) :
    ∃ (t : ℕ) (final : MachineState),
      execute directionNormalizeProgram t s = some final ∧ Halted directionNormalizeProgram final ∧
      (∀ j < count, final.memory (destination + j) = s.memory (source + j) / (D : ℝ)) ∧
      (∀ k, k < destination ∨ destination + count ≤ k → final.memory k = s.memory k) ∧
      (∀ j < count, final.memory (source + j) = s.memory (source + j)) ∧
      final.indices 0 = count ∧ (∀ r, 7 ≤ r → final.indices r = s.indices r) ∧
      final.registers 9 = (D : ℝ) ∧
      (∀ r, r ≠ 8 → r ≠ 9 → final.registers r = s.registers r) ∧ t ≤ 7 * count + 7 := by
  have hInv : directionNormalizeInvariant source destination D s.memory s.registers 0
      (directionNormalizeReady s source destination D) := by
    refine ⟨by simp [directionNormalizeReady, copyWordsReady], by simp [directionNormalizeReady, copyWordsReady],
      by simp [directionNormalizeReady], ?_, ?_⟩
    · simp [directionNormalizeReady, copyWordsReady, memoryBlockWrite_zero]
    · intro r hr8 hr9
      simp [directionNormalizeReady, hr9]
  obtain ⟨t, final, he, hh, hMemory, hRealDenom, hRealFrame, ht⟩ :=
    directionNormalizeProgram_loop count source destination D s.memory s.registers hD hSeparate
      (directionNormalizeReady s source destination D) rfl (by simp [directionNormalizeReady, copyWordsReady])
      (by simpa [directionNormalizeReady, copyWordsReady] using hCount)
      (by simp [directionNormalizeReady, copyWordsReady]) hInv
  have hExec : execute directionNormalizeProgram (6 + t) s = some final := by
    rw [execute_add, directionNormalizeProgram_setup s source destination D hpc hSource hDestination hDenom,
      Option.bind_some]
    exact he
  have hOutside : ∀ k, k < destination ∨ destination + count ≤ k → final.memory k = s.memory k := by
    intro k hk
    rw [hMemory]
    exact memoryBlockWrite_outside s.memory destination count (fun r => s.memory (source + r) / (D : ℝ)) k hk
  refine ⟨6 + t, final, hExec, hh, ?_, hOutside, ?_, ?_, ?_, hRealDenom, hRealFrame, by omega⟩
  · intro j hj
    rw [hMemory]
    exact memoryBlockWrite_inside s.memory destination count (fun r => s.memory (source + r) / (D : ℝ)) j hj
  · intro j hj
    exact hOutside (source + j) (by omega)
  · exact (execute_keeps_index directionNormalizeProgram 0 (6 + t) s final
      directionNormalizeProgram_keeps_count hExec).trans hCount
  · exact execute_keeps_large_indices directionNormalizeProgram 7 (6 + t) s final
      directionNormalizeProgram_index_writes hExec

theorem directionNormalize_in_caller (before after : Program) (stop : Instruction)
    (count source destination D : ℕ) (s : MachineState) (hpc : s.pc = before.length)
    (hCount : s.indices 0 = count) (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination)
    (hDenom : s.indices 17 = D) (hD : 0 < D)
    (hSeparate : destination + count ≤ source ∨ source + count ≤ destination) :
    ∃ (t : ℕ) (final : MachineState),
      execute (embedProgram before directionNormalizeProgram after stop) t s = some final ∧
      (embedProgram before directionNormalizeProgram after stop)[final.pc]? = some stop ∧
      (∀ j < count, final.memory (destination + j) = s.memory (source + j) / (D : ℝ)) ∧
      (∀ k, k < destination ∨ destination + count ≤ k → final.memory k = s.memory k) ∧
      (∀ j < count, final.memory (source + j) = s.memory (source + j)) ∧
      final.indices 0 = count ∧ (∀ r, 7 ≤ r → final.indices r = s.indices r) ∧
      final.registers 9 = (D : ℝ) ∧
      (∀ r, r ≠ 8 → r ≠ 9 → final.registers r = s.registers r) ∧ t ≤ 7 * count + 7 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hWords, hOutside, hInputs, hCountFinal, hIndices, hRealDenom, hRealFrame, ht⟩ :=
    directionNormalizeProgram_correct count source destination D initial rfl hCount hSource hDestination
      hDenom hD hSeparate
  have hstart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨t, relocateState before.length final, ?_, ?_, hWords, hOutside, hInputs,
    hCountFinal, hIndices, hRealDenom, hRealFrame, ht⟩
  · simpa only [hstart] using embedProgram_execute before directionNormalizeProgram after stop t initial final he
  · exact embedProgram_halt_target before directionNormalizeProgram after stop final hh

/-- False uses the count n; true uses twice the supplied positive scale in index18. -/
def directionScalePrefix : Bool → Program
  | false => [.indexLiteral 6 0 1, .indexAdd 17 0 6 2]
  | true => [.indexLiteral 6 2 1, .indexMul 17 18 6 2]

noncomputable def directionScaleDenominator (dyadic : Bool) (s : MachineState) : ℕ :=
  if dyadic then 2 * s.indices 18 else s.indices 0

def directionScaleProgram (dyadic : Bool) : Program :=
  embedProgram (directionScalePrefix dyadic) directionNormalizeProgram [] .halt

def directionByCountProgram : Program := directionScaleProgram false

def directionByDyadicProgram : Program := directionScaleProgram true

theorem directionScalePrefix_length (dyadic : Bool) : (directionScalePrefix dyadic).length = 2 := by
  cases dyadic <;> rfl

theorem directionScaleProgram_length (dyadic : Bool) : (directionScaleProgram dyadic).length = 16 := by
  simp [directionScaleProgram, embedProgram, directionScalePrefix_length, directionNormalizeProgram_length]

noncomputable def directionScaleReady (dyadic : Bool) (s : MachineState) : MachineState :=
  {s with
    pc := 2
    indices := Function.update (Function.update s.indices 6 (if dyadic then 2 else 0)) 17
      (directionScaleDenominator dyadic s)}

theorem directionScaleProgram_setup (dyadic : Bool) (s : MachineState) (hpc : s.pc = 0) :
    execute (directionScaleProgram dyadic) 2 s = some (directionScaleReady dyadic s) := by
  cases dyadic <;>
    simp [execute, step, directionScaleProgram, embedProgram, directionScalePrefix,
      hpc, directionScaleReady, directionScaleDenominator, Nat.mul_comm]

structure DirectionScaledWords (count source destination D : ℕ) (initial final : MachineState) : Prop where
  words : ∀ j < count, final.memory (destination + j) = initial.memory (source + j) / (D : ℝ)
  outside : ∀ k, k < destination ∨ destination + count ≤ k → final.memory k = initial.memory k
  input : ∀ j < count, final.memory (source + j) = initial.memory (source + j)
  count : final.indices 0 = count
  denominator : final.indices 17 = D
  indices : ∀ r, 7 ≤ r → r ≠ 17 → final.indices r = initial.indices r
  realDenominator : final.registers 9 = (D : ℝ)
  registers : ∀ r, r ≠ 8 → r ≠ 9 → final.registers r = initial.registers r

/-- Both denominator preparations are executed and charged: a zero literal and
index copy for n, or a two literal and integer multiplication for 2s. -/
theorem directionScaleProgram_correct (dyadic : Bool) (count source destination : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = count)
    (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination)
    (hD : 0 < directionScaleDenominator dyadic s)
    (hSeparate : destination + count ≤ source ∨ source + count ≤ destination) :
    ∃ (t : ℕ) (final : MachineState),
      execute (directionScaleProgram dyadic) t s = some final ∧ Halted (directionScaleProgram dyadic) final ∧
      DirectionScaledWords count source destination (directionScaleDenominator dyadic s) s final ∧
      t ≤ 7 * count + 9 := by
  let ready := directionScaleReady dyadic s
  obtain ⟨t, final, he, hstop, hWords, hOutside, hInput, hCountFinal, hIndices,
      hRealDenom, hRegisters, ht⟩ :=
    directionNormalize_in_caller (directionScalePrefix dyadic) [] .halt count source destination
      (directionScaleDenominator dyadic s) ready
      (by simp [ready, directionScaleReady, directionScalePrefix_length])
      (by simpa [ready, directionScaleReady] using hCount)
      (by simpa [ready, directionScaleReady] using hSource)
      (by simpa [ready, directionScaleReady] using hDestination)
      (by simp [ready, directionScaleReady]) hD hSeparate
  have he' : execute (directionScaleProgram dyadic) t ready = some final := he
  have hExec : execute (directionScaleProgram dyadic) (2 + t) s = some final := by
    rw [execute_add, directionScaleProgram_setup dyadic s hpc, Option.bind_some]
    exact he'
  refine ⟨2 + t, final, hExec, hstop, ?_, by omega⟩
  refine ⟨hWords, hOutside, hInput, hCountFinal, ?_, ?_, hRealDenom, hRegisters⟩
  · simpa [ready, directionScaleReady] using hIndices 17 (by omega)
  · intro r hr hne
    simpa [ready, directionScaleReady, hne, show r ≠ 6 by omega] using hIndices r hr

theorem directionScale_in_caller (before after : Program) (stop : Instruction) (dyadic : Bool)
    (count source destination : ℕ) (s : MachineState) (hpc : s.pc = before.length)
    (hCount : s.indices 0 = count) (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination)
    (hD : 0 < directionScaleDenominator dyadic s)
    (hSeparate : destination + count ≤ source ∨ source + count ≤ destination) :
    ∃ (t : ℕ) (final : MachineState),
      execute (embedProgram before (directionScaleProgram dyadic) after stop) t s = some final ∧
      (embedProgram before (directionScaleProgram dyadic) after stop)[final.pc]? = some stop ∧
      DirectionScaledWords count source destination (directionScaleDenominator dyadic s) s final ∧
      t ≤ 7 * count + 9 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hScaled, ht⟩ := directionScaleProgram_correct dyadic count source destination
    initial rfl hCount hSource hDestination hD hSeparate
  have hstart : relocateState before.length initial = s := by
    cases s with
    | mk pc registers indices memory =>
      change pc = before.length at hpc
      subst pc
      simp [relocateState, initial]
  refine ⟨t, relocateState before.length final, ?_, ?_, ?_, ht⟩
  · simpa only [hstart] using embedProgram_execute before (directionScaleProgram dyadic) after stop t initial final he
  · exact embedProgram_halt_target before (directionScaleProgram dyadic) after stop final hh
  · rcases hScaled with ⟨hw, ho, hi, hc, hd, hm, hr, hf⟩
    exact ⟨hw, ho, hi, hc, hd, hm, hr, hf⟩

theorem directionScaledWords_signs (count source destination D : ℕ) (initial final : MachineState)
    (h : DirectionScaledWords count source destination D initial final)
    (hSigns : ∀ j < count, initial.memory (source + j) = 1 ∨ initial.memory (source + j) = -1) :
    ∀ j < count, final.memory (destination + j) = 1 / (D : ℝ) ∨
      final.memory (destination + j) = -(1 / (D : ℝ)) := by
  intro j hj
  rw [h.words j hj]
  rcases hSigns j hj with hs | hs
  · left; rw [hs]
  · right; rw [hs]; ring

/-- This is an embedding interpretation of real output words, not a materialized
interleaved real/imaginary array. -/
theorem directionReal_signs_complex (x : ℝ) (D : ℕ)
    (h : x = 1 / (D : ℝ) ∨ x = -(1 / (D : ℝ))) :
    Complex.ofReal x = 1 / (D : ℂ) ∨ Complex.ofReal x = -(1 / (D : ℂ)) := by
  rcases h with h | h
  · left
    rw [h]
    change Complex.ofRealHom (1 / (D : ℝ)) = 1 / (D : ℂ)
    rw [map_div₀, map_one, map_natCast]
  · right
    rw [h]
    change Complex.ofRealHom (-(1 / (D : ℝ))) = -(1 / (D : ℂ))
    rw [map_neg, map_div₀, map_one, map_natCast]

theorem directionByCountProgram_correct (n source destination : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hn : s.indices 0 = n) (hPositive : 0 < n)
    (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination)
    (hSeparate : destination + n ≤ source ∨ source + n ≤ destination)
    (hSigns : ∀ j < n, s.memory (source + j) = 1 ∨ s.memory (source + j) = -1) :
    ∃ (t : ℕ) (final : MachineState),
      execute directionByCountProgram t s = some final ∧ Halted directionByCountProgram final ∧
      DirectionScaledWords n source destination n s final ∧
      (∀ j < n, final.memory (destination + j) = 1 / (n : ℝ) ∨
        final.memory (destination + j) = -(1 / (n : ℝ))) ∧
      (∀ j < n, Complex.ofReal (final.memory (destination + j)) = 1 / (n : ℂ) ∨
        Complex.ofReal (final.memory (destination + j)) = -(1 / (n : ℂ))) ∧ t ≤ 7 * n + 9 := by
  have hD : 0 < directionScaleDenominator false s := by
    simpa [directionScaleDenominator, hn] using hPositive
  obtain ⟨t, final, he, hh, hScaled, ht⟩ :=
    directionScaleProgram_correct false n source destination s hpc hn hSource hDestination hD hSeparate
  have hScaledN : DirectionScaledWords n source destination n s final := by
    simpa [directionScaleDenominator, hn] using hScaled
  have hReal := directionScaledWords_signs n source destination n s final hScaledN hSigns
  exact ⟨t, final, he, hh, hScaledN, hReal,
    fun j hj => directionReal_signs_complex _ n (hReal j hj), ht⟩

/-- Index18 supplies a positive dyadic scale s from its separate computation.
The program computes 2s, casts it, and scales the n real signs. -/
theorem directionByDyadicProgram_correct (n scale source destination : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hn : s.indices 0 = n) (hScale : s.indices 18 = scale) (hPositive : 0 < scale)
    (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination)
    (hSeparate : destination + n ≤ source ∨ source + n ≤ destination)
    (hSigns : ∀ j < n, s.memory (source + j) = 1 ∨ s.memory (source + j) = -1) :
    ∃ (t : ℕ) (final : MachineState),
      execute directionByDyadicProgram t s = some final ∧ Halted directionByDyadicProgram final ∧
      DirectionScaledWords n source destination (2 * scale) s final ∧
      (∀ j < n, final.memory (destination + j) = 1 / ((2 * scale : ℕ) : ℝ) ∨
        final.memory (destination + j) = -(1 / ((2 * scale : ℕ) : ℝ))) ∧
      (∀ j < n, Complex.ofReal (final.memory (destination + j)) = 1 / ((2 * scale : ℕ) : ℂ) ∨
        Complex.ofReal (final.memory (destination + j)) = -(1 / ((2 * scale : ℕ) : ℂ))) ∧
      t ≤ 7 * n + 9 := by
  have hD : 0 < directionScaleDenominator true s := by
    simp only [directionScaleDenominator, hScale, ite_true]
    omega
  obtain ⟨t, final, he, hh, hScaled, ht⟩ :=
    directionScaleProgram_correct true n source destination s hpc hn hSource hDestination hD hSeparate
  have hScaledD : DirectionScaledWords n source destination (2 * scale) s final := by
    simpa [directionScaleDenominator, hScale] using hScaled
  have hReal := directionScaledWords_signs n source destination (2 * scale) s final hScaledD hSigns
  exact ⟨t, final, he, hh, hScaledD, hReal,
    fun j hj => directionReal_signs_complex _ (2 * scale) (hReal j hj), ht⟩

theorem directionScale_linear_bound (n t : ℕ) (hn : 1 ≤ n) (ht : t ≤ 7 * n + 9) : t ≤ 16 * n := by
  omega

end DeterministicSpectralRegularisation

