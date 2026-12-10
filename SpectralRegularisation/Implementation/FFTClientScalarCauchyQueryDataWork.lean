module

/- Attributed actual arbitrary-query cofactor consumer port of ScalarCauchyQueryDataWork;
original source SHA256 460766d887a79b910f44fe4cc32225a3a03c20461ec5665c35e9f27d4aa3d622.
Actual polynomial calls use the verified fixed32 FFT backend. The internal compile-time
radix threshold is 32; every runtime dimension, independent rank, zero dimension, repeated
query, source span, Away premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyQueryProgramWork
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyEvaluationSecondWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyQueryData
open Polynomial NLAPolynomialProductTreeLayout NLAFFTClientPolynomialMultipointLayout
open NLAFFTClientScalarCauchyNumeratorSetup NLAFFTClientPolynomialWeightedTreeInvariant

def capacity (m : ℕ) : ℕ := 2^Nat.clog 2 m+1

def firstArena (k m B : ℕ) : ℕ := NLAFFTClientScalarCauchyNumeratorSetup.endAddress k m B

def firstEnd (k m r B : ℕ) : ℕ :=
  NLAFFTClientMultipointAllocationResult.arenaEnd k (capacity m) r (firstArena k m B)

def outputBase (k m r B : ℕ) : ℕ :=
  NLAFFTClientMultipointAllocationResult.arenaEnd k (capacity m) r (firstEnd k m r B)

def finalEnd (k m r B : ℕ) : ℕ := outputBase k m r B+2*r

def numeratorValuesBase (k m r B : ℕ) : ℕ :=
  NLAFFTClientMultipointAllocationResult.outputBase k r (firstArena k m B)

def denominatorValuesBase (k m r B : ℕ) : ℕ :=
  NLAFFTClientMultipointAllocationResult.outputBase k r (firstEnd k m r B)

theorem numerator_degree (m : ℕ) (points a b : ℕ→ℂ) :
  (NLAScalarCauchyNumeratorAlgebra.numerator m points a b).degree<(capacity m:WithBot ℕ) := by
  simpa only [capacity,NLAFFTClientScalarCauchyEvaluationData.capacity] using
    NLAFFTClientScalarCauchyEvaluationData.numerator_degree m points a b

theorem denominator_degree (m : ℕ) (points : ℕ→ℂ) :
  (NLAPolynomialInterpolationAlgebra.pointProduct m points).degree<(capacity m:WithBot ℕ) := by
  simpa only [capacity,NLAFFTClientScalarCauchyEvaluationData.capacity] using
    NLAFFTClientScalarCauchyEvaluationData.denominator_degree m points

theorem root_table_ends (k m B : ℕ) :
  levelBase (treeBase m B) (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m)+2*capacity m≤firstArena k m B ∧
  levelBase (weightedBase k (treeBase m B) (Nat.clog 2 m))
    (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m)+2*capacity m≤firstArena k m B := by
  simpa only [capacity,NLAFFTClientScalarCauchyEvaluationData.capacity,firstArena,
    NLAFFTClientScalarCauchyEvaluationData.nodeBase] using NLAFFTClientScalarCauchyEvaluationData.root_table_ends k m B

theorem firstArena_ge (k m B : ℕ) : B≤firstArena k m B := by
  have h:=NLAFFTClientScalarCauchyNumeratorSetup.endAddress_ge k m B
  unfold NLAFFTClientScalarCauchyNumeratorSetup.treeBase at h
  unfold firstArena
  omega

end NLAFFTClientScalarCauchyQueryData
