module

/- Attributed higher-client port of ReferenceCauchyPencilInterpolationDataWork; original
guarded source SHA256 930c5f46e98ffdab6350dd7bd1090fe3cf2cabb7d812ce73fbbdd9e0c2416660.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilInterpolationCallsWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilValuesDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilInterpolationData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilInterpolationProgram NLAFFTClientReferenceCauchyPencilInterpolationCalls

def liveEnd (n B : ℕ) : ℕ:=B+2*samples n
def valueBase (radix n k B : ℕ) : ℕ:=
  NLAFFTClientReferenceCauchyPencilValuesData.outputBase radix n k (liveEnd n B)
def nodeBase (radix n k B : ℕ) : ℕ:=
  NLAFFTClientReferenceCauchyPencilValuesData.finalEnd radix n k (liveEnd n B)
def interpolationBase (radix n k B : ℕ) : ℕ:=nodeBase radix n k B+2*samples n
def scratchEnd (radix n k B : ℕ) : ℕ:=
  NLAFFTClientPolynomialInterpolationLayout.endAddress radix (samples n) (interpolationBase radix n k B)

structure Cached (n k B : ℕ) (s : MachineState) : Prop where
  base : s.indices 49100=B
  order : s.indices 49101=n
  width : s.indices 49102=k
  count : s.indices 49103=samples n
  words : s.indices 49104=2*samples n
  live : s.indices 49105=liveEnd n B
  zero : s.indices 49190=0
  one : s.indices 49191=1
  two : s.indices 49192=2

def slots : List ℕ:=[49100,49101,49102,49103,49104,49105,49190,49191,49192]

theorem cached_transfer (n k B : ℕ) (s t : MachineState) (h : Cached n k B s)
    (hi : ∀i∈slots,t.indices i=s.indices i) : Cached n k B t := by
  constructor
  · exact (hi 49100 (by simp [slots])).trans h.base
  · exact (hi 49101 (by simp [slots])).trans h.order
  · exact (hi 49102 (by simp [slots])).trans h.width
  · exact (hi 49103 (by simp [slots])).trans h.count
  · exact (hi 49104 (by simp [slots])).trans h.words
  · exact (hi 49105 (by simp [slots])).trans h.live
  · exact (hi 49190 (by simp [slots])).trans h.zero
  · exact (hi 49191 (by simp [slots])).trans h.one
  · exact (hi 49192 (by simp [slots])).trans h.two

theorem cached_high_transfer (n k B threshold : ℕ) (s t : MachineState)
    (h : Cached n k B s) (hThreshold : threshold≤49100)
    (hi : ∀i,threshold≤ i → t.indices i=s.indices i) : Cached n k B t := by
  apply cached_transfer n k B s t h
  intro i hmem
  apply hi
  simp [slots] at hmem
  omega

theorem reserved_cache (radix n k B : ℕ) (s : MachineState)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k) (hB : s.indices 47606=B) :
    Cached n k B (prepared radix 0 1 reserveAssignments s) := by
  constructor <;>
    simp [prepared_index,reserveAssignments,run,applyAssignment,value,destination,
      hn,hk,hB,samples,liveEnd,Nat.mul_comm]

theorem reserved_arena (radix n k B : ℕ) (s : MachineState)
    (hn : s.indices 47600=n) (hB : s.indices 47606=B) :
    (prepared radix 0 1 reserveAssignments s).indices 47606=liveEnd n B := by
  simp [prepared_index,reserveAssignments,run,applyAssignment,value,destination,
    hn,hB,samples,liveEnd,Nat.mul_comm]

theorem reserve_raw (radix : ℕ) (s : MachineState) (i : ℕ)
    (hi : i < 49100) (hArena : i≠47606) :
    (prepared radix 0 1 reserveAssignments s).indices i=s.indices i := by
  apply prepared_high
  intro a ha
  have hd : ∀a∈reserveAssignments,destination a=47606 ∨ 49100≤ destination a := by
    simp [reserveAssignments,destination]
  have hda:=hd a ha
  omega

theorem cached_prepared (radix b next n k B : ℕ) (s : MachineState)
    (h : Cached n k B s) (xs : List Assignment)
    (hx : xs=nodeAssignments ∨ xs=interpolationAssignments ∨
      xs=copyAssignments ∨ xs=returnAssignments) :
    Cached n k B (prepared radix b next xs s) := by
  apply cached_transfer n k B s _ h
  intro i hmem
  apply prepared_high
  intro a ha
  have hdisjoint : ∀i∈slots,∀a∈xs,i≠destination a := by
    rcases hx with rfl|rfl|rfl|rfl <;>
      simp [slots,nodeAssignments,interpolationAssignments,copyAssignments,returnAssignments,destination]
  exact hdisjoint i hmem a ha

theorem setting_high (radix b next : ℕ) (xs : List Assignment) (s : MachineState)
    (hx : xs=reserveAssignments ∨ xs=nodeAssignments ∨ xs=interpolationAssignments ∨
      xs=copyAssignments ∨ xs=returnAssignments)
    (i : ℕ) (hi : 49200≤ i) :
    (prepared radix b next xs s).indices i=s.indices i := by
  apply prepared_high
  intro a ha
  have hd : ∀a∈xs,destination a < 49200 := by
    rcases hx with rfl|rfl|rfl|rfl|rfl <;>
      simp [reserveAssignments,nodeAssignments,interpolationAssignments,copyAssignments,
        returnAssignments,destination]
  have hda:=hd a ha
  omega

theorem prepared_pc (radix b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared radix b next xs s).pc=address radix next := rfl

theorem liveEnd_ge (n B : ℕ) : B≤ liveEnd n B := by
  unfold liveEnd
  omega

theorem nodeBase_ge_live (radix n k B : ℕ) : liveEnd n B≤ nodeBase radix n k B := by
  have h:=NLAFFTClientReferenceCauchyPencilKTableFrames.tableEnd_ge_base radix n k (liveEnd n B)
  unfold nodeBase NLAFFTClientReferenceCauchyPencilValuesData.finalEnd
    NLAFFTClientReferenceCauchyPencilValuesData.arenaBase NLAFFTClientReferenceCauchyPencilValuesData.outputBase
  omega

theorem values_before_nodes (radix n k B : ℕ) :
    valueBase radix n k B+2*samples n≤ nodeBase radix n k B := by
  unfold valueBase nodeBase NLAFFTClientReferenceCauchyPencilValuesData.finalEnd
    NLAFFTClientReferenceCauchyPencilValuesData.arenaBase
  omega

theorem interpolationBase_ge_live (radix n k B : ℕ) :
    liveEnd n B≤ interpolationBase radix n k B := by
  have h:=nodeBase_ge_live radix n k B
  unfold interpolationBase
  omega

theorem scratchEnd_ge_interpolation (radix n k B : ℕ) :
    interpolationBase radix n k B≤ scratchEnd radix n k B := by
  have h:=NLAFFTClientPolynomialInterpolationLayout.weightBase_ge radix (samples n)
    (interpolationBase radix n k B)
  dsimp only [scratchEnd,NLAFFTClientPolynomialInterpolationLayout.endAddress,
    NLAFFTClientPolynomialWeightedTreeInvariant.weightedBase,NLAPolynomialProductTreeLayout.levelBase,
    NLAFFTClientPolynomialInterpolationLayout.weightedTreeBase]
  omega

theorem coefficient_pointer_ge (radix m A : ℕ) :
    A≤ NLAPolynomialProductTreeLayout.levelBase
      (NLAFFTClientPolynomialWeightedTreeInvariant.weightedBase radix
        (NLAFFTClientPolynomialInterpolationLayout.weightedTreeBase radix m A) (Nat.clog 2 m))
      (2*(67*radix+4)) (Nat.clog 2 m) (Nat.clog 2 m) := by
  have h:=NLAFFTClientPolynomialInterpolationLayout.weightBase_ge radix m A
  dsimp only [NLAFFTClientPolynomialWeightedTreeInvariant.weightedBase,
    NLAPolynomialProductTreeLayout.levelBase,NLAFFTClientPolynomialInterpolationLayout.weightedTreeBase]
  omega

end NLAFFTClientReferenceCauchyPencilInterpolationData
