module

/- Persistent actual product rows and progressively computed weighted rows.
   No desired interpolation coefficients or execution traces are inputs. -/
public import SpectralRegularisation.Implementation.PolynomialWeightedTreeProductCallWork

@[expose] public section

noncomputable section
namespace NLAPolynomialWeightedTreeInvariant
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAPolynomialWeightedTreeProgram NLAPolynomialWeightedTreeSetup
open NLAPolynomialProductTreeLayout NLAPolynomialProductTreeAlgebra
open NLAPolynomialInterpolationTreeAlgebra

def weightedBase (k B K : ℕ) : ℕ := levelBase B (67*k+4) K (K+1)
def fixedSlots : List ℕ := [3100,3101,3102,3103,3104,3105,3106,3107,3108,3109,3111]

structure FixedData (k m K source weightsSource B : ℕ) (s : MachineState) : Prop where
  count : s.indices 3100=m
  points : s.indices 3101=source
  weights : s.indices 3102=weightsSource
  productBase : s.indices 3103=B
  leaves : s.indices 3104=2^K
  depth : s.indices 3105=K
  scale : s.indices 3106=67*k+4
  weightedScale : s.indices 3107=2*(67*k+4)
  one : s.indices 3108=1
  two : s.indices 3109=2
  weightedBaseIndex : s.indices 3111=weightedBase k B K

structure TreeInvariant (initial : MachineState) (k m K source weightsSource B : ℕ)
    (points weights : ℕ → ℂ) (h : ℕ) (s : MachineState) : Prop where
  fixed : FixedData k m K source weightsSource B s
  level : s.indices 3112=h
  nodes : s.indices 3113=nodeCount K h
  capacity : s.indices 3114=coefficientCapacity h
  productCursor : s.indices 3115=levelBase B (67*k+4) K h
  weightedCursor : s.indices 3116=levelBase (weightedBase k B K) (2*(67*k+4)) K h
  productStride : s.indices 3117=(67*k+4)*coefficientCapacity h
  weightedStride : s.indices 3118=(2*(67*k+4))*coefficientCapacity h
  nextWeightedCursor : s.indices 3120=levelBase (weightedBase k B K) (2*(67*k+4)) K (h+1)
  productCoefficients : ∀ a≤K, ∀ i<nodeCount K a, ∀ c<coefficientCapacity a,
    readComplex s.memory (levelBase B (67*k+4) K a+i*((67*k+4)*coefficientCapacity a)) c=
      (nodePolynomial m points a i).coeff c
  weightedCoefficients : ∀ a≤h, ∀ i<nodeCount K a, ∀ c<coefficientCapacity a,
    readComplex s.memory (levelBase (weightedBase k B K) (2*(67*k+4)) K a+
      i*((2*(67*k+4))*coefficientCapacity a)) c=(weightedNode m points weights a i).coeff c
  memory : ∀ z, z<B ∨ levelBase (weightedBase k B K) (2*(67*k+4)) K (h+1)≤z →
    s.memory z=initial.memory z
  indices : ∀ r, 3140≤r → s.indices r=initial.indices r
  registers : ∀ r, 32≤r → s.registers r=initial.registers r

theorem FixedData.transfer (k m K source weightsSource B : ℕ) (s t : MachineState)
    (h : FixedData k m K source weightsSource B s)
    (hi : ∀ r∈fixedSlots, t.indices r=s.indices r) : FixedData k m K source weightsSource B t := by
  refine {
    count := (hi 3100 (by decide)).trans h.count
    points := (hi 3101 (by decide)).trans h.points
    weights := (hi 3102 (by decide)).trans h.weights
    productBase := (hi 3103 (by decide)).trans h.productBase
    leaves := (hi 3104 (by decide)).trans h.leaves
    depth := (hi 3105 (by decide)).trans h.depth
    scale := (hi 3106 (by decide)).trans h.scale
    weightedScale := (hi 3107 (by decide)).trans h.weightedScale
    one := (hi 3108 (by decide)).trans h.one
    two := (hi 3109 (by decide)).trans h.two
    weightedBaseIndex := (hi 3111 (by decide)).trans h.weightedBaseIndex }

theorem fixedSlots_high (r : ℕ) (hr : r∈fixedSlots) : 3100≤r := by
  simp [fixedSlots] at hr
  omega

theorem setup_fixed_frame (k b next : ℕ) (assignments : List NLANaturalIndexCode.Assignment)
    (s : MachineState)
    (hWhich : assignments=loopAssignments ∨ assignments=halfAssignments ∨
      assignments=parentAssignments ∨ assignments=advanceAssignments) :
    ∀ r∈fixedSlots, (prepared k b next assignments s).indices r=s.indices r := by
  intro r hr
  apply setup_index
  rcases hWhich with rfl|rfl|rfl|rfl <;>
    simp [fixedSlots] at hr <;>
    simp [loopAssignments,halfAssignments,parentAssignments,advanceAssignments,NLANaturalIndexCode.destination] <;> omega

theorem weightedBase_ge_productBase (k B K : ℕ) : B≤weightedBase k B K := by
  simp only [weightedBase,levelBase]
  omega

end NLAPolynomialWeightedTreeInvariant
