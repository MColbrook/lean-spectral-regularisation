module

/- Attributed source port of PolynomialMultipointInvariantWork; original pinned source SHA256 c376719dad7f501a1001571ea8f843a08d3ffbd5f40d7992144739b8c76b284b. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointCallsWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMultipointInvariant
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialMultipointProgram
  NLAFFTClientPolynomialMultipointSetup NLAFFTClientPolynomialMultipointLayout NLAPolynomialProductTreeLayout
  NLAPolynomialProductTreeAlgebra NLAPolynomialRemainderTreeAlgebra

def fixedSlots : List ℕ := [2605,2606,2607,2608,2609,2614,2616]

structure FixedData (k K B : ℕ) (s : MachineState) : Prop where
  leaves : s.indices 2605 = 2^K
  depth : s.indices 2606 = K
  rootPointer : s.indices 2607 = levelBase B (67*k+4) K K
  scale : s.indices 2608 = 67*k+4
  remainder : s.indices 2609 = treeEnd B (67*k+4) K
  rowWords : s.indices 2614 = 2*(2^K)
  workspace : s.indices 2616 = NLAFFTClientPolynomialMultipointLayout.workspace (treeEnd B (67*k+4) K) (2^K) K

structure MultipointInvariant (initial : MachineState) (k N m K B : ℕ) (p : Polynomial ℂ) (points : ℕ → ℂ)
    (a : ℕ) (s : MachineState) : Prop where
  fixed : FixedData k K B s
  counter : s.indices 2630 = a
  limit : s.indices 2631 = K
  one : s.indices 2632 = 1
  currentWidth : s.indices 2633 = width K a
  nodes : s.indices 2634 = 2^a
  treeCursor : s.indices 2635 = levelBase B (67*k+4) K (K-a)
  remainderCursor : s.indices 2636 = remainderBase (treeEnd B (67*k+4) K) (2^K) a
  nextCursor : s.indices 2637 = remainderBase (treeEnd B (67*k+4) K) (2^K) (a+1)
  two : s.indices 2638 = 2
  tree : ∀ h ≤ K, ∀ i < nodeCount K h, ∀ c < coefficientCapacity h,
    readComplex s.memory (levelBase B (67*k+4) K h+i*((67*k+4)*coefficientCapacity h)) c =
      (nodePolynomial m points h i).coeff c
  remainders : ∀ i < 2^a, ∀ c < width K a,
    readComplex s.memory (remainderBase (treeEnd B (67*k+4) K) (2^K) a+i*(2*width K a)) c =
      (nodeRemainder p m points (K-a) i).coeff c
  memory : ∀ x, x < B ∨ NLAFFTClientPolynomialMultipointLayout.workspaceEnd k
      (NLAFFTClientPolynomialMultipointLayout.workspace (treeEnd B (67*k+4) K) (2^K) K) N (2^K) ≤ x →
    s.memory x = initial.memory x
  indices : ∀ r, 2700 ≤ r → s.indices r = initial.indices r
  registers : ∀ r, 32 ≤ r → s.registers r = initial.registers r

theorem FixedData.transfer (k K B : ℕ) (old new : MachineState) (hFixed : FixedData k K B old)
    (hFrame : ∀ r ∈ fixedSlots, new.indices r = old.indices r) : FixedData k K B new := by
  exact ⟨(hFrame 2605 (by decide)).trans hFixed.leaves,(hFrame 2606 (by decide)).trans hFixed.depth,
    (hFrame 2607 (by decide)).trans hFixed.rootPointer,
    (hFrame 2608 (by decide)).trans hFixed.scale,(hFrame 2609 (by decide)).trans hFixed.remainder,
    (hFrame 2614 (by decide)).trans hFixed.rowWords,(hFrame 2616 (by decide)).trans hFixed.workspace⟩

theorem fixedSlots_high (r : ℕ) (hr : r ∈ fixedSlots) : 2605 ≤ r := by
  simp [fixedSlots] at hr
  omega

theorem setup_fixed_frame (k b next : ℕ) (assignments : List NLANaturalIndexCode.Assignment) (s : MachineState)
    (hWhich : assignments = loopAssignments ∨ assignments = halfAssignments ∨
      assignments = levelAssignments ∨ assignments = advanceAssignments) :
    ∀ r ∈ fixedSlots, (prepared k b next assignments s).indices r = s.indices r := by
  intro r hr
  apply setup_index
  rcases hWhich with rfl|rfl|rfl|rfl <;>
    simp [fixedSlots] at hr <;>
    simp [loopAssignments,halfAssignments,levelAssignments,advanceAssignments,NLANaturalIndexCode.destination] <;> omega

theorem invariant_at_pc (initial s : MachineState) (k N m K B a pc : ℕ) (p : Polynomial ℂ) (points : ℕ → ℂ)
    (h : MultipointInvariant initial k N m K B p points a s) :
    MultipointInvariant initial k N m K B p points a {s with pc := pc} := by
  exact ⟨FixedData.transfer k K B s {s with pc := pc} h.fixed (fun _ _ => rfl),
    h.counter,h.limit,h.one,h.currentWidth,h.nodes,h.treeCursor,h.remainderCursor,h.nextCursor,
    h.two,h.tree,h.remainders,h.memory,h.indices,h.registers⟩

theorem tree_before_remainders (old new : ℕ → ℝ) (B D K h i : ℕ) (hD : 2 ≤ D) (hh : h ≤ K)
    (hi : i < nodeCount K h) (hFrame : ∀ x, x < treeEnd B D K → new x = old x) :
    ∀ c < coefficientCapacity h,
      readComplex new (levelBase B D K h+i*(D*coefficientCapacity h)) c =
      readComplex old (levelBase B D K h+i*(D*coefficientCapacity h)) c := by
  apply NLAPolynomialProductTreeLeafLoop.readComplex_low_frame old new
    (levelBase B D K h+i*(D*coefficientCapacity h)) (coefficientCapacity h) (treeEnd B D K) hFrame
  exact (NLAFFTClientPolynomialProductTreeRootInvariant.row_end B D K h i hD hi).trans
    (levelBase_monotone B D K (by omega))

end NLAFFTClientPolynomialMultipointInvariant
