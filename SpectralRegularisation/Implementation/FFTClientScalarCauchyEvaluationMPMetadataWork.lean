module

/- Attributed higher-client port of ScalarCauchyEvaluationMPMetadataWork; original guarded
source SHA256 0e13906e6b8eb54664f296d7096943e355b1aa4b1cec657a3fb0157357715167. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyEvaluationPrefixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyEvaluationMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientScalarCauchyEvaluationProgram NLAFFTClientScalarCauchyEvaluationData

def numeratorValuesBase (k m B : ℕ) : ℕ :=
  NLAFFTClientMultipointAllocationResult.outputBase k (samples m) (firstArena k m B)

def denominatorValuesBase (k m B : ℕ) : ℕ :=
  NLAFFTClientMultipointAllocationResult.outputBase k (samples m) (firstEnd k m B)

theorem arenaEnd_expansion (k N m B : ℕ) :
    NLAFFTClientMultipointAllocationResult.arenaEnd k N m B=
      NLAFFTClientMultipointAllocationResult.compactFront k m B+(134*k+24)*(N+2^Nat.clog 2 m+2) := rfl

theorem denominator_values (k m points a b B : ℕ) (s : MachineState)
    (h : Geometry k m points a b B s)
    (hLeaves : s.indices 2605=2^Nat.clog 2 (samples m))
    (hFront : s.indices 2616=NLAFFTClientMultipointAllocationResult.compactFront k (samples m) (firstArena k m B))
    (hOut : s.indices 2636=numeratorValuesBase k m B) :
    Geometry k m points a b B (run denominatorAssignments s) ∧
      (run denominatorAssignments s).indices 42317=numeratorValuesBase k m B ∧
      (run denominatorAssignments s).indices 42318=firstEnd k m B ∧
      (run denominatorAssignments s).indices 0=capacity m ∧
      (run denominatorAssignments s).indices 1=samples m ∧
      (run denominatorAssignments s).indices 15=denominatorSource k m B ∧
      (run denominatorAssignments s).indices 16=nodeBase k m B ∧
      (run denominatorAssignments s).indices 17=firstEnd k m B := by
  constructor
  · exact geometry_run k m points a b B s h denominatorAssignments
      (by simp [geometryAddresses,denominatorAssignments,destination])
  · simp [run,denominatorAssignments,applyAssignment,destination,value,hLeaves,hFront,hOut,
      h.zero,h.two,h.factor,h.capacity,h.samples,h.denominator,h.nodeBase,
      firstEnd,arenaEnd_expansion]

theorem quotient_values (k m points a b B : ℕ) (s : MachineState)
    (h : Geometry k m points a b B s) (hNumerator : s.indices 42317=numeratorValuesBase k m B)
    (hLeaves : s.indices 2605=2^Nat.clog 2 (samples m))
    (hFront : s.indices 2616=NLAFFTClientMultipointAllocationResult.compactFront k (samples m) (firstEnd k m B))
    (hOut : s.indices 2636=denominatorValuesBase k m B) :
    Geometry k m points a b B (run quotientAssignments s) ∧
      (run quotientAssignments s).indices 42324=outputBase k m B ∧
      (run quotientAssignments s).indices 0=samples m ∧
      (run quotientAssignments s).indices 15=numeratorValuesBase k m B ∧
      (run quotientAssignments s).indices 16=denominatorValuesBase k m B ∧
      (run quotientAssignments s).indices 17=outputBase k m B := by
  constructor
  · exact geometry_run k m points a b B s h quotientAssignments
      (by simp [geometryAddresses,quotientAssignments,destination])
  · simp [run,quotientAssignments,applyAssignment,destination,value,hNumerator,hLeaves,hFront,hOut,
      h.zero,h.two,h.factor,h.capacity,h.samples,outputBase,arenaEnd_expansion]

theorem return_values (k m points a b B : ℕ) (s : MachineState)
    (h : Geometry k m points a b B s) (hOut : s.indices 42324=outputBase k m B) :
    (run returnAssignments s).indices 0=samples m ∧
      (run returnAssignments s).indices 16=outputBase k m B ∧
      (run returnAssignments s).indices 17=finalEnd k m B := by
  simp [run,returnAssignments,applyAssignment,destination,value,h.zero,h.two,h.samples,hOut,finalEnd]

end NLAFFTClientScalarCauchyEvaluationMetadata
