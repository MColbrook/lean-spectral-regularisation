module

/- Attributed source port of PolynomialInterpolationLayoutWork; original pinned source SHA256 bddcbcdc9df4a733508c981bd0b9bf4b671da531189b7f30a5857bb00127bf95. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationCallsWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialInterpolationLayout
open DeterministicSpectralRegularisation NLAPolynomialProductTreeLayout NLAFFTClientPolynomialMultipointLayout

def derivativeBase (k m B : ℕ) : ℕ := treeEnd B (67*k+4) (Nat.clog 2 m)
def multipointBase (k m B : ℕ) : ℕ := derivativeBase k m B+2*(2^Nat.clog 2 m)
def evaluationBase (k m B : ℕ) : ℕ :=
  remainderBase (treeEnd (multipointBase k m B) (67*k+4) (Nat.clog 2 m)) (2^Nat.clog 2 m) (Nat.clog 2 m)
def weightBase (k m B : ℕ) : ℕ := workspaceEnd k
  (workspace (treeEnd (multipointBase k m B) (67*k+4) (Nat.clog 2 m)) (2^Nat.clog 2 m) (Nat.clog 2 m))
  (2^Nat.clog 2 m) (2^Nat.clog 2 m)
def weightedTreeBase (k m B : ℕ) : ℕ := weightBase k m B+2*m
def endAddress (k m B : ℕ) : ℕ := levelBase
  (NLAFFTClientPolynomialWeightedTreeInvariant.weightedBase k (weightedTreeBase k m B) (Nat.clog 2 m))
  (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m+1)

theorem derivativeBase_ge (k m B : ℕ) : B≤derivativeBase k m B := by
  simp only [derivativeBase,treeEnd,levelBase]
  omega

theorem derivative_input_before (k m B : ℕ) :
    levelBase B (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m)+2*(2^Nat.clog 2 m+1)≤derivativeBase k m B := by
  rw [derivativeBase,treeEnd_from_root]
  have h := Nat.mul_le_mul_right (2^Nat.clog 2 m+1) (show 2≤67*k+4 by omega)
  omega

theorem weightBase_from_evaluation (k m B : ℕ) :
    weightBase k m B=evaluationBase k m B+2*(2^Nat.clog 2 m)+(134*k+24)*(2*(2^Nat.clog 2 m)+2) := by
  simp only [weightBase,evaluationBase,workspaceEnd,workspace,remainderBase,globalSize]
  ring

theorem evaluation_words_before_weights (k m B : ℕ) : evaluationBase k m B+2*m≤weightBase k m B := by
  rw [weightBase_from_evaluation]
  have h := Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide : 1<2) m)
  omega

theorem multipointBase_ge (k m B : ℕ) : B≤multipointBase k m B :=
  (derivativeBase_ge k m B).trans (Nat.le_add_right _ _)

theorem weightBase_ge (k m B : ℕ) : B≤weightBase k m B := by
  rw [weightBase_from_evaluation]
  have hTree : multipointBase k m B≤treeEnd (multipointBase k m B) (67*k+4) (Nat.clog 2 m) := by
    simp only [treeEnd,levelBase]
    omega
  have hEval : multipointBase k m B≤evaluationBase k m B := by
    simp only [evaluationBase,remainderBase]
    omega
  have h := multipointBase_ge k m B
  omega

theorem endAddress_ge (k m B : ℕ) : weightedTreeBase k m B≤endAddress k m B := by
  simp only [endAddress,NLAFFTClientPolynomialWeightedTreeInvariant.weightedBase,levelBase]
  omega

def fixedSlots : List ℕ := [4000,4001,4002,4003,4004,4005,4006,4007,4010]

structure PrefixData (k m source valuesSource B : ℕ) (s : MachineState) : Prop where
  count : s.indices 4000=m
  points : s.indices 4001=source
  values : s.indices 4002=valuesSource
  base : s.indices 4003=B
  leaves : s.indices 4004=2^Nat.clog 2 m
  depth : s.indices 4005=Nat.clog 2 m
  capacity : s.indices 4006=2^Nat.clog 2 m+1
  productPointer : s.indices 4007=levelBase B (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m)
  derivativePointer : s.indices 4010=derivativeBase k m B

theorem PrefixData.transfer (k m source valuesSource B : ℕ) (s t : MachineState)
    (h : PrefixData k m source valuesSource B s) (hi : ∀ r∈fixedSlots,t.indices r=s.indices r) :
    PrefixData k m source valuesSource B t := by
  exact {
    count := (hi 4000 (by decide)).trans h.count
    points := (hi 4001 (by decide)).trans h.points
    values := (hi 4002 (by decide)).trans h.values
    base := (hi 4003 (by decide)).trans h.base
    leaves := (hi 4004 (by decide)).trans h.leaves
    depth := (hi 4005 (by decide)).trans h.depth
    capacity := (hi 4006 (by decide)).trans h.capacity
    productPointer := (hi 4007 (by decide)).trans h.productPointer
    derivativePointer := (hi 4010 (by decide)).trans h.derivativePointer }

theorem fixedSlots_high (r : ℕ) (hr : r∈fixedSlots) : 4000≤r := by
  simp [fixedSlots] at hr
  omega

theorem setup_fixed_frame (k b next : ℕ) (assignments : List NLANaturalIndexCode.Assignment) (s : MachineState)
    (hWhich : assignments=NLAFFTClientPolynomialInterpolationProgram.multipointAssignments ∨
      assignments=NLAFFTClientPolynomialInterpolationProgram.weightAssignments k ∨
      assignments=NLAFFTClientPolynomialInterpolationProgram.weightedAssignments) :
    ∀ r∈fixedSlots,(NLAFFTClientPolynomialInterpolationSetup.prepared k b next assignments s).indices r=s.indices r := by
  intro r hr
  apply NLAFFTClientPolynomialInterpolationSetup.setup_index
  rcases hWhich with rfl|rfl|rfl <;>
    simp [fixedSlots] at hr <;>
    simp [NLAFFTClientPolynomialInterpolationProgram.multipointAssignments,NLAFFTClientPolynomialInterpolationProgram.weightAssignments,
      NLAFFTClientPolynomialInterpolationProgram.weightedAssignments,NLANaturalIndexCode.destination] <;> omega

end NLAFFTClientPolynomialInterpolationLayout
