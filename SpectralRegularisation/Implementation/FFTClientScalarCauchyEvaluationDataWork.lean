module

/- Attributed higher-client port of ScalarCauchyEvaluationDataWork; original guarded source
SHA256 ded2a6de6cc585e5dba6907758cca8401be01ffac4c02d93c203ec01a330f5a5. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyEvaluationProgramWork
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyNumeratorAllocationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyEvaluationData
open Polynomial NLAPolynomialProductTreeLayout NLAFFTClientPolynomialMultipointLayout
open NLAFFTClientScalarCauchyNumeratorSetup NLAFFTClientPolynomialWeightedTreeInvariant

def capacity (m : ℕ) : ℕ := 2^Nat.clog 2 m+1

def samples (m : ℕ) : ℕ := m+1

def nodeBase (k m B : ℕ) : ℕ := NLAFFTClientScalarCauchyNumeratorSetup.endAddress k m B

def firstArena (k m B : ℕ) : ℕ := nodeBase k m B+2*samples m

def firstEnd (k m B : ℕ) : ℕ :=
  NLAFFTClientMultipointAllocationResult.arenaEnd k (capacity m) (samples m) (firstArena k m B)

def outputBase (k m B : ℕ) : ℕ :=
  NLAFFTClientMultipointAllocationResult.arenaEnd k (capacity m) (samples m) (firstEnd k m B)

def finalEnd (k m B : ℕ) : ℕ := outputBase k m B+2*samples m

theorem capacity_large (m : ℕ) : m<capacity m := by
  have h:=Nat.le_pow_clog (by decide : 1<2) m
  unfold capacity
  omega

theorem numerator_degree (m : ℕ) (points a b : ℕ→ℂ) :
    (NLAScalarCauchyNumeratorAlgebra.numerator m points a b).degree<(capacity m:WithBot ℕ) := by
  have h : (NLAScalarCauchyNumeratorAlgebra.numerator m points a b).degree<(m:WithBot ℕ) := by
    simpa only [NLAScalarCauchyNumeratorAlgebra.numerator,Finset.card_range] using
      NLAPolynomialInterpolationTreeAlgebra.weightedProduct_degree
        (Finset.range m) points (fun i=>a i*b i)
  have hm : m≤capacity m:=(capacity_large m).le
  exact h.trans_le (by exact_mod_cast hm)

theorem denominator_degree (m : ℕ) (points : ℕ→ℂ) :
    (NLAPolynomialInterpolationAlgebra.pointProduct m points).degree<(capacity m:WithBot ℕ) := by
  have hd : (NLAPolynomialInterpolationAlgebra.pointProduct m points).natDegree=m :=
    NLAPolynomialProductTreeProduct.pointProduct_natDegree m points
  exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (hd.trans_lt (capacity_large m)))

theorem root_table_ends (k m B : ℕ) :
    levelBase (treeBase m B) (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m)+2*capacity m≤nodeBase k m B ∧
    levelBase (weightedBase k (treeBase m B) (Nat.clog 2 m))
      (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m)+2*capacity m≤nodeBase k m B := by
  have hn:=levelBase_succ (weightedBase k (treeBase m B) (Nat.clog 2 m))
    (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m)
  have hp:=levelBase_succ (treeBase m B) (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m)
  simp only [nodeCount_last,coefficientCapacity,Nat.one_mul] at hn hp
  have hProduct : weightedBase k (treeBase m B) (Nat.clog 2 m)≤nodeBase k m B := by
    unfold nodeBase NLAFFTClientScalarCauchyNumeratorSetup.endAddress levelBase
    omega
  change _≤nodeBase k m B ∧ _≤nodeBase k m B
  constructor
  · have h2 : 2*capacity m≤(67*k+4)*capacity m:=Nat.mul_le_mul_right _ (by omega)
    unfold weightedBase at hProduct
    rw [hp] at hProduct
    unfold capacity at h2 ⊢
    omega
  · have h2 : 2*capacity m≤(2*(67*k+4))*capacity m:=Nat.mul_le_mul_right _ (by omega)
    change _≤levelBase (weightedBase k (treeBase m B) (Nat.clog 2 m))
      (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m+1)
    rw [hn]
    unfold capacity at h2 ⊢
    omega

end NLAFFTClientScalarCauchyEvaluationData
