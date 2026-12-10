module

public import SpectralRegularisation.Implementation.BatchedModularPaddingWork
public import SpectralRegularisation.Implementation.BatchedPolynomialReshapeWork

@[expose] public section

/-! Explicit general-length modular-sum algorithm obtained from the BJMS2017
degree-halving core. All reciprocal/truncation/padding/reversal data below
are constructed, not supplied certificates. This mathematical algorithm is
not yet a uniform real-field RAM implementation or a fast-cost theorem. -/
set_option autoImplicit false
noncomputable section
namespace NLABatchedModularAlgorithm
open Polynomial Matrix NLABatchedModularPadding NLABatchedWeightedReversal
open scoped BigOperators Classical

variable {K : Type*} [Field K] {α β : ℕ}

def depth (n : ℕ) : ℕ := Nat.clog 2 (n-1)

def computedModularSum (n m : ℕ) (Q : K[X])
    (U V : Fin α → K[X]) (W : Fin β → K[X]) : Fin β → K[X] :=
  let N := paddedOrder n
  let d := N-n
  let paddedQ := X^d*Q
  let paddedV := fun l => X^d*V l
  let transformed := NLABatchedModularCore.core (depth n) 1 (reversedWeights m U)
    (singleLeft N paddedQ paddedV) (singleRight N W)
  fun j => ((∑ l,U l*paddedV l)*W j-paddedQ*(transformed j).reflect (m+N-3)) /ₘ X^d

theorem padded_precision (n : ℕ) : paddedOrder n-1=2^(depth n)*1 := by
  simp only [paddedOrder,NLANewtonDivisionAlgebra.dyadicOrder,depth,Nat.add_sub_cancel,mul_one]

/-- Every order is reduced to one derived dyadic core, with the padding
removed exactly. Constant monic modulus and zero channel/output dimensions
are included; no power-of-two or quotient witness is an input. -/
theorem computedModularSum_correct (n m : ℕ) (hm : 0 < m)
    (Q : K[X]) (U V : Fin α → K[X]) (W : Fin β → K[X])
    (hQ : Q.Monic) (hQn : Q.natDegree=n)
    (hU : ∀ l,(U l).degree < m) (hV : ∀ l,(V l).degree<n) (hW : ∀ j,(W j).degree<n) :
    computedModularSum n m Q U V W=(fun j => ∑ l,U l*((V l*W j) %ₘ Q)) := by
  let N := paddedOrder n
  let d := N-n
  have hN : n≤N := paddedOrder_ge n
  have hN2 : 2≤N := paddedOrder_ge_two n
  have hQpad := padded_modulus n N hN Q hQ hQn
  have hVpad : ∀ l,(X^d*V l).degree<(N : WithBot ℕ) := by
    intro l
    exact padded_degree n N hN (V l) (hV l)
  have hWpad : ∀ j,(W j).degree<(N : WithBot ℕ) := by
    intro j
    exact (hW j).trans_le (by exact_mod_cast hN)
  have hCore := weighted_remainders_from_core N m (depth n) 1 hN2 hm (padded_precision n)
    (X^d*Q) U (fun l => X^d*V l) W hQpad.1 hQpad.2 hU hVpad hWpad
  funext j
  have hRemove := remove_padding d Q U V W hQ j
  rw [congrFun hCore j] at hRemove
  exact hRemove

end NLABatchedModularAlgorithm
