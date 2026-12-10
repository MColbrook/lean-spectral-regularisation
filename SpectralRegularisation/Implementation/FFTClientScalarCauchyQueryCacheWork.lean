module

/- Attributed actual arbitrary-query cofactor consumer port of ScalarCauchyQueryCacheWork;
original source SHA256 b96161276a72c24f2ee0503b78da68ccbc3c3d00f73aa953c21277664394cf14.
Actual polynomial calls use the verified fixed32 FFT backend. The internal compile-time
radix threshold is 32; every runtime dimension, independent rank, zero dimension, repeated
query, source span, Away premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyQueryMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyQueryMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientScalarCauchyQueryProgram

def geometryAddresses : List ℕ :=
  [42300,42301,42302,42303,42304,42305,42306,42310,42311,42312,42313,42314,42316,42320,42321,42322,42323]

theorem geometry_transfer (k m r points a b queries B : ℕ) (s t : MachineState)
    (h : Geometry k m r points a b queries B s)
    (hi : ∀ i∈geometryAddresses,t.indices i=s.indices i) : Geometry k m r points a b queries B t := by
  constructor
  · constructor
    · exact (hi _ (by decide)).trans h.count
    · exact (hi _ (by decide)).trans h.nodes
    · exact (hi _ (by decide)).trans h.left
    · exact (hi _ (by decide)).trans h.right
    · exact (hi _ (by decide)).trans h.arena
    · exact (hi _ (by decide)).trans h.queryCount
    · exact (hi _ (by decide)).trans h.querySource
    · exact (hi _ (by decide)).trans h.zero
  · exact (hi _ (by decide)).trans h.one
  · exact (hi _ (by decide)).trans h.two
  · exact (hi _ (by decide)).trans h.factor
  · exact (hi _ (by decide)).trans h.capacity
  · exact (hi _ (by decide)).trans h.denominator
  · exact (hi _ (by decide)).trans h.numerator
  · exact (hi _ (by decide)).trans h.nodeBase
  · exact (hi _ (by decide)).trans h.samples
  · exact (hi _ (by decide)).trans h.firstArena

theorem geometry_high_transfer (k m r points a b queries B : ℕ) (s t : MachineState)
    (h : Geometry k m r points a b queries B s)
    (hi : ∀ i : ℕ,42300 ≤ i → t.indices i=s.indices i) : Geometry k m r points a b queries B t := by
  apply geometry_transfer k m r points a b queries B s t h
  intro i hm
  apply hi
  simp [geometryAddresses] at hm
  omega

theorem geometry_run (k m r points a b queries B : ℕ) (s : MachineState) (h : Geometry k m r points a b queries B s)
    (args : List Assignment) (hw : ∀ i∈geometryAddresses,∀ a∈args,i≠destination a) :
    Geometry k m r points a b queries B (run args s) := by
  apply geometry_transfer k m r points a b queries B s _ h
  intro i hi
  exact run_index_outside args s i (hw i hi)

theorem prepared_high (k b next i : ℕ) (args : List Assignment) (s : MachineState)
    (hi : 42400 ≤ i) (hw : ∀ a∈args,destination a<42400) :
    (prepared k b next args s).indices i=s.indices i := by
  apply prepared_index
  intro a ha
  have h:=hw a ha
  omega

end NLAFFTClientScalarCauchyQueryMetadata
