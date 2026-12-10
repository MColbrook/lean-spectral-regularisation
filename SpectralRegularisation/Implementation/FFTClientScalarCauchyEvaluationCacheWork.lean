module

/- Attributed higher-client port of ScalarCauchyEvaluationCacheWork; original guarded source
SHA256 f9e1ed7303ed5849fd3bf67115d6fe373dcb9058d471a19786ca98ae786748be. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyEvaluationMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyEvaluationMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientScalarCauchyEvaluationProgram

def geometryAddresses : List ℕ :=
  [42300,42301,42302,42303,42304,42310,42311,42312,42313,42314,42316,42320,42321,42322,42323]

theorem geometry_transfer (k m points a b B : ℕ) (s t : MachineState)
    (h : Geometry k m points a b B s)
    (hi : ∀ i∈geometryAddresses,t.indices i=s.indices i) : Geometry k m points a b B t := by
  constructor
  · constructor
    · exact (hi _ (by decide)).trans h.count
    · exact (hi _ (by decide)).trans h.nodes
    · exact (hi _ (by decide)).trans h.left
    · exact (hi _ (by decide)).trans h.right
    · exact (hi _ (by decide)).trans h.arena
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

theorem geometry_high_transfer (k m points a b B : ℕ) (s t : MachineState)
    (h : Geometry k m points a b B s)
    (hi : ∀ i : ℕ,42300 ≤ i → t.indices i=s.indices i) : Geometry k m points a b B t := by
  apply geometry_transfer k m points a b B s t h
  intro i hm
  apply hi
  simp [geometryAddresses] at hm
  omega

theorem geometry_run (k m points a b B : ℕ) (s : MachineState) (h : Geometry k m points a b B s)
    (args : List Assignment) (hw : ∀ i∈geometryAddresses,∀ a∈args,i≠destination a) :
    Geometry k m points a b B (run args s) := by
  apply geometry_transfer k m points a b B s _ h
  intro i hi
  exact run_index_outside args s i (hw i hi)

theorem prepared_high (k b next i : ℕ) (args : List Assignment) (s : MachineState)
    (hi : 42400 ≤ i) (hw : ∀ a∈args,destination a<42400) :
    (prepared k b next args s).indices i=s.indices i := by
  apply prepared_index
  intro a ha
  have h:=hw a ha
  omega

end NLAFFTClientScalarCauchyEvaluationMetadata
