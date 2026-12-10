module

public import SpectralRegularisation.Implementation.RootSeedTargetRowProgramWork

@[expose] public section

/-! A persistent frame for the actual target polynomial, nodes and source
coefficient data. Row outputs may change low31 and32..35; only their
proved unchanged fields are used to retain the earlier target result. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTargetRowRetained
open Polynomial DeterministicSpectralRegularisation NLANaturalIndexCode
  NLAPolynomialDegree NLARootSeedKrylovWordBridge NLARootSeedRowUpdateMachine
  NLARootSeedTargetProductProgram
open scoped BigOperators

def StableIndex (i : ℕ) : Prop := i=0 ∨ i=4500 ∨ (15 ≤ i ∧ i ≤ 30) ∨ (66800 ≤ i ∧ i ≠ 93200)

structure Frame (initial final : MachineState) : Prop where
  indices : ∀ i,StableIndex i → final.indices i=initial.indices i
  reals : ∀ i,10 ≤ i → final.registers i=initial.registers i
  memory_prefix : ∀ x,x < differenceBase initial → final.memory x=initial.memory x
  frontier : initial.indices 31 ≤ final.indices 31

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem row_keeps_precision : programKeepsIndex rowUpdateProgram 4500 := by
  unfold programKeepsIndex
  decide

theorem word_below (initial final : MachineState) (h : Frame initial final)
    (source count : ℕ) (hSpan : source+2*count ≤ differenceBase initial) (j : ℕ) (hj : j < count) :
    readComplex final.memory source j=readComplex initial.memory source j := by
  simp only [readComplex,h.memory_prefix _ (by omega : source+2*j < differenceBase initial),
    h.memory_prefix _ (by omega : source+2*j+1 < differenceBase initial)]

theorem coefficient_data {initial final : MachineState} (hData : CoefficientData initial)
    (h : Frame initial final) : CoefficientData final := by
  apply hData.prefix_transfer (h.indices 0 (by left;rfl))
    (h.indices 16 (by unfold StableIndex;omega)) (h.indices 26 (by unfold StableIndex;omega))
    (h.indices 29 (by unfold StableIndex;omega)) (h.indices 30 (by unfold StableIndex;omega)) h.frontier
  intro x hx
  exact h.memory_prefix x (by unfold differenceBase;omega)

theorem target_polynomial {initial final : MachineState} (h : Frame initial final)
    (hNodes : initial.indices 91051+2*initial.indices 0 ≤ initial.indices 31) :
    targetPolynomial final=targetPolynomial initial := by
  unfold targetPolynomial NLAPolynomialProductTreeProduct.pointProduct
  rw [h.indices 0 (by left;rfl),h.indices 91051 (by unfold StableIndex;omega)]
  apply Finset.prod_congr rfl
  intro j hj
  congr 2
  exact word_below initial final h (initial.indices 91051) (initial.indices 0)
    (by unfold differenceBase;omega) j (Finset.mem_range.mp hj)

theorem target_result {source initial final : MachineState}
    (h : NLARootSeedTargetPoleExecution.Result source initial) (hFrame : Frame initial final) :
    NLARootSeedTargetPoleExecution.Result source final := by
  have h0 : final.indices 0=initial.indices 0 := hFrame.indices 0 (by left;rfl)
  have hDimension := h.dimension
  have h51 : final.indices 91051=initial.indices 91051 := hFrame.indices 91051 (by unfold StableIndex;omega)
  have h50 : final.indices 91050=initial.indices 91050 := hFrame.indices 91050 (by unfold StableIndex;omega)
  have hNodes : initial.indices 91051+2*initial.indices 0 ≤ initial.indices 31 := by rw [h.dimension];exact h.nodes_end
  have hPoly := target_polynomial hFrame hNodes
  have hNode (i : Fin (source.indices 0)) : readComplex final.memory (final.indices 91051) i=
      readComplex initial.memory (initial.indices 91051) i := by
    rw [h51]
    exact word_below initial final hFrame (initial.indices 91051) (source.indices 0)
      (by unfold differenceBase;omega) i.val i.is_lt
  have hH : matrixWords (initial.indices 0) (initial.indices 16) final.memory=
      matrixWords (initial.indices 0) (initial.indices 16) initial.memory :=
    NLARootSeedInverseMachine.matrix_below _ _ (initial.indices 31) initial final h.coefficient_data.h_end
      (fun x hx => hFrame.memory_prefix x (by unfold differenceBase;omega))
  have hFSpan := (h.coefficient_data.layout.sources_before_difference).2.2.2
  constructor
  · exact h0.trans h.dimension
  · exact (hFrame.indices 91000 (by unfold StableIndex;omega)).trans h.cachedDimension
  · exact (hFrame.indices 91010 (by unfold StableIndex;omega)).trans h.level
  · exact (hFrame.indices 4500 (by unfold StableIndex;omega)).trans h.precision
  · exact (hFrame.reals 190 (by decide)).trans h.step
  · rw [hFrame.reals 190 (by decide)];exact h.positive
  · intro i hi hj
    exact (hFrame.indices i (by unfold StableIndex;omega)).trans (h.metadata i hi hj)
  · exact (hFrame.reals 90000 (by decide)).trans h.savedDelta
  · exact h.frontier_mono.trans hFrame.frontier
  · rw [h51]
    exact h.nodes_end.trans hFrame.frontier
  · intro x hx
    exact (hFrame.memory_prefix x (by have hh:=h.frontier_mono;unfold differenceBase;omega)).trans (h.memory_prefix x hx)
  · exact coefficient_data h.coefficient_data hFrame
  · rw [h0,hFrame.indices 16 (by unfold StableIndex;omega),hH]
    exact h.charpoly
  · rw [hPoly];exact h.monic
  · rw [hPoly];exact h.degree
  · intro j hj
    rw [h50,hPoly,word_below initial final hFrame (initial.indices 91050) (initial.indices 0+1)
      hFSpan j (by rw [h.dimension];omega)]
    exact h.coefficients j hj
  · intro i
    rw [hNode i];exact h.node_norm i
  · intro i j hij
    change (readComplex final.memory (final.indices 91051) i).re <
      (readComplex final.memory (final.indices 91051) j).re
    rw [hNode i,hNode j];exact h.node_strictMono hij
  · intro i j hij
    change readComplex final.memory (final.indices 91051) i=
      readComplex final.memory (final.indices 91051) j at hij
    rw [hNode i,hNode j] at hij
    exact h.node_injective hij
  · intro i j hne
    rw [hNode i,hNode j];exact h.node_gap i j hne
  · rw [hPoly];exact h.coefficient_error

end NLARootSeedTargetRowRetained
end
