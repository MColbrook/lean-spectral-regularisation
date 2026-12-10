module

/- Attributed actual arbitrary-query cofactor consumer port of
ScalarCauchyQueryMPMetadataWork; original source SHA256
7c7883ee5b89fbed9361b2c4f452c4bd11d6baae92c4d9abc874f88dbf34c833. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyQueryPrefixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyQueryMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientScalarCauchyQueryProgram NLAFFTClientScalarCauchyQueryData

theorem arenaEnd_expansion (k N m B : ℕ) :
    NLAFFTClientMultipointAllocationResult.arenaEnd k N m B=
      NLAFFTClientMultipointAllocationResult.compactFront k m B+(134*k+24)*(N+2^Nat.clog 2 m+2) := rfl

theorem denominator_values (k m r points a b queries B : ℕ) (s : MachineState)
    (h : Geometry k m r points a b queries B s)
    (hLeaves : s.indices 2605=2^Nat.clog 2 (r))
    (hFront : s.indices 2616=NLAFFTClientMultipointAllocationResult.compactFront k (r) (firstArena k m B))
    (hOut : s.indices 2636=numeratorValuesBase k m r B) :
    Geometry k m r points a b queries B (run denominatorAssignments s) ∧
      (run denominatorAssignments s).indices 42317=numeratorValuesBase k m r B ∧
      (run denominatorAssignments s).indices 42318=firstEnd k m r B ∧
      (run denominatorAssignments s).indices 0=capacity m ∧
      (run denominatorAssignments s).indices 1=r ∧
      (run denominatorAssignments s).indices 15=denominatorSource k m B ∧
      (run denominatorAssignments s).indices 16=queries ∧
      (run denominatorAssignments s).indices 17=firstEnd k m r B := by
  constructor
  · exact geometry_run k m r points a b queries B s h denominatorAssignments
      (by simp [geometryAddresses,denominatorAssignments,destination])
  · simp [run,denominatorAssignments,applyAssignment,destination,value,hLeaves,hFront,hOut,
      h.zero,h.two,h.factor,h.capacity,h.samples,h.denominator,h.nodeBase,
      firstEnd,arenaEnd_expansion]

theorem quotient_values (k m r points a b queries B : ℕ) (s : MachineState)
    (h : Geometry k m r points a b queries B s) (hNumerator : s.indices 42317=numeratorValuesBase k m r B)
    (hLeaves : s.indices 2605=2^Nat.clog 2 (r))
    (hFront : s.indices 2616=NLAFFTClientMultipointAllocationResult.compactFront k (r) (firstEnd k m r B))
    (hOut : s.indices 2636=denominatorValuesBase k m r B) :
    Geometry k m r points a b queries B (run quotientAssignments s) ∧
      (run quotientAssignments s).indices 42324=outputBase k m r B ∧
      (run quotientAssignments s).indices 0=r ∧
      (run quotientAssignments s).indices 15=numeratorValuesBase k m r B ∧
      (run quotientAssignments s).indices 16=denominatorValuesBase k m r B ∧
      (run quotientAssignments s).indices 17=outputBase k m r B := by
  constructor
  · exact geometry_run k m r points a b queries B s h quotientAssignments
      (by simp [geometryAddresses,quotientAssignments,destination])
  · simp [run,quotientAssignments,applyAssignment,destination,value,hNumerator,hLeaves,hFront,hOut,
      h.zero,h.two,h.factor,h.capacity,h.samples,outputBase,arenaEnd_expansion]

theorem return_values (k m r points a b queries B : ℕ) (s : MachineState)
    (h : Geometry k m r points a b queries B s) (hOut : s.indices 42324=outputBase k m r B) :
    (run returnAssignments s).indices 0=r ∧
      (run returnAssignments s).indices 16=outputBase k m r B ∧
      (run returnAssignments s).indices 17=finalEnd k m r B := by
  simp [run,returnAssignments,applyAssignment,destination,value,h.zero,h.two,h.samples,hOut,finalEnd]

end NLAFFTClientScalarCauchyQueryMetadata
