module

/- Attributed source port of PolynomialProductTreeRootInvariantWork; original pinned source SHA256 42ad5e593437b6b0b45f0a437f642d8a077e12764166c9c816fce52cb2286c10. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeRootCallsWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTreeRootInvariant
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialProductTreeRootProgram
  NLAFFTClientPolynomialProductTreeRootSetup NLAPolynomialProductTreeLayout NLAPolynomialProductTreeAlgebra

def fixedSlots : List ℕ := [2200,2201,2202,2210,2211,2212,2215,2216]

structure FixedData (k m K source B : ℕ) (s : MachineState) : Prop where
  count : s.indices 2200 = m
  leaves : s.indices 2201 = 2^K
  depth : s.indices 2202 = K
  pointBase : s.indices 2210 = source
  treeBase : s.indices 2211 = B
  scale : s.indices 2212 = 67*k+4
  one : s.indices 2215 = 1
  two : s.indices 2216 = 2

structure TreeInvariant (initial : MachineState) (k m K source B : ℕ) (points : ℕ → ℂ)
    (h : ℕ) (s : MachineState) : Prop where
  fixed : FixedData k m K source B s
  level : s.indices 2203 = h
  nodes : s.indices 2204 = nodeCount K h
  capacity : s.indices 2205 = coefficientCapacity h
  sourceCursor : s.indices 2206 = levelBase B (67*k+4) K h
  stride : s.indices 2207 = (67*k+4)*coefficientCapacity h
  nextCursor : s.indices 2208 = levelBase B (67*k+4) K (h+1)
  coefficients : ∀ a ≤ h, ∀ i < nodeCount K a, ∀ c < coefficientCapacity a,
    readComplex s.memory (levelBase B (67*k+4) K a+i*((67*k+4)*coefficientCapacity a)) c =
      (nodePolynomial m points a i).coeff c
  memory : ∀ x, x < B ∨ levelBase B (67*k+4) K (h+1) ≤ x → s.memory x = initial.memory x
  indices : ∀ r, 2230 ≤ r → s.indices r = initial.indices r
  registers : ∀ r, 32 ≤ r → s.registers r = initial.registers r

theorem FixedData.transfer (k m K source B : ℕ) (old new : MachineState)
    (hFixed : FixedData k m K source B old)
    (hFrame : ∀ r ∈ fixedSlots, new.indices r = old.indices r) : FixedData k m K source B new := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hFrame 2200 (by decide)).trans hFixed.count
  · exact (hFrame 2201 (by decide)).trans hFixed.leaves
  · exact (hFrame 2202 (by decide)).trans hFixed.depth
  · exact (hFrame 2210 (by decide)).trans hFixed.pointBase
  · exact (hFrame 2211 (by decide)).trans hFixed.treeBase
  · exact (hFrame 2212 (by decide)).trans hFixed.scale
  · exact (hFrame 2215 (by decide)).trans hFixed.one
  · exact (hFrame 2216 (by decide)).trans hFixed.two

theorem setup_fixed_frame (k b next : ℕ) (assignments : List NLANaturalIndexCode.Assignment) (s : MachineState)
    (hWhich : assignments = loopAssignments ∨ assignments = halfAssignments ∨
      assignments = parentAssignments ∨ assignments = advanceAssignments) :
    ∀ r ∈ fixedSlots, (prepared k b next assignments s).indices r = s.indices r := by
  intro r hr
  apply setup_index
  rcases hWhich with rfl|rfl|rfl|rfl <;>
    simp [fixedSlots] at hr <;>
    simp [loopAssignments,halfAssignments,parentAssignments,advanceAssignments,NLANaturalIndexCode.destination] <;> omega

theorem fixedSlots_high (r : ℕ) (hr : r ∈ fixedSlots) : 2200 ≤ r := by
  simp [fixedSlots] at hr
  omega

theorem row_end (B D K a i : ℕ) (hD : 2 ≤ D) (hi : i < nodeCount K a) :
    levelBase B D K a+i*(D*coefficientCapacity a)+2*coefficientCapacity a ≤ levelBase B D K (a+1) := by
  rw [levelBase_succ]
  have hRow := Nat.mul_le_mul_right (D*coefficientCapacity a) (show i+1 ≤ nodeCount K a by omega)
  have hWords := Nat.mul_le_mul_right (coefficientCapacity a) hD
  rw [Nat.add_mul,Nat.one_mul] at hRow
  omega

theorem previous_level_preserved (old new : ℕ → ℝ) (B D K h a i : ℕ)
    (hD : 2 ≤ D) (ha : a ≤ h) (hi : i < nodeCount K a)
    (hFrame : ∀ x, x < levelBase B D K (h+1) → new x = old x) :
    ∀ c < coefficientCapacity a,
      readComplex new (levelBase B D K a+i*(D*coefficientCapacity a)) c =
        readComplex old (levelBase B D K a+i*(D*coefficientCapacity a)) c := by
  apply NLAPolynomialProductTreeLeafLoop.readComplex_low_frame old new
    (levelBase B D K a+i*(D*coefficientCapacity a)) (coefficientCapacity a) (levelBase B D K (h+1)) hFrame
  exact (row_end B D K a i hD hi).trans (levelBase_monotone B D K (by omega))

theorem extended_tree_memory (initial old new : ℕ → ℝ) (B D K h : ℕ)
    (hOld : ∀ x, x < B ∨ levelBase B D K (h+1) ≤ x → old x = initial x)
    (hNew : ∀ x, x < levelBase B D K (h+1) ∨ levelBase B D K (h+2) ≤ x → new x = old x) :
    ∀ x, x < B ∨ levelBase B D K (h+2) ≤ x → new x = initial x := by
  intro x hx
  have hBase : B ≤ levelBase B D K (h+1) := by simp only [levelBase];omega
  have hNext := levelBase_monotone B D K (show h+1 ≤ h+2 by omega)
  exact (hNew x (by rcases hx with h|h;exact Or.inl (by omega);exact Or.inr h)).trans
    (hOld x (by rcases hx with h|h;exact Or.inl h;exact Or.inr (by omega)))

end NLAFFTClientPolynomialProductTreeRootInvariant
