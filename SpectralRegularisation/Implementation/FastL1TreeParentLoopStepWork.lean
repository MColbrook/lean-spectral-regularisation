module

public import SpectralRegularisation.Implementation.FastL1TreeParentLoopDataWork
public import SpectralRegularisation.Implementation.FastL1TreeBoundaryFramesWork
public import SpectralRegularisation.Implementation.FastL1TreeBoundaryCallerWork

@[expose] public section

/-! One executed descending parent step constructs its node from the
already constructed children, preserves every larger boundary and every
dynamic cell, and returns to the actual guard in twenty-seven ticks. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeParentLoopStep
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1Record
  NLAFastL1TreeBoundaryData NLAFastL1TreeNodes NLAFastL1TreeBoundaryFrames
  NLAFastL1TreeBoundaryCaller NLAFastL1TopTwoCellData
  NLAFastL1TreeParentLoopProgram NLAFastL1TreeParentLoopData

theorem parent_step (P treeBase k : ℕ) (xs : List Record) (s : MachineState)
    (hp : s.pc=7) (h : Data P xs treeBase (k+1) s) :
    ∃ final,execute parentLoopProgram 27 s=some final ∧ final.pc=6 ∧
      Data P xs treeBase k final ∧
      (∀ a,a<treeBase+9*k ∨ treeBase+9*k+3 ≤ a → final.memory a=s.memory a) ∧
      (∀ (f : ℕ → ℝ) i a b,Cell s.memory (treeBase+9*i) f a b →
        Cell final.memory (treeBase+9*i) f a b) := by
  let prepared : MachineState:=run prepareAssignments s
  have hPrep:=prepare_execute s hp
  have hpcPrepared : prepared.pc=(header++prepareCode).length:=by
    simp [prepared,run_pc,hp,prepareAssignments,header_length,prepareCode_length]
  have hPreparedMemory : prepared.memory=s.memory:=run_memory prepareAssignments s
  rcases prepare_values P treeBase k xs s h with
    ⟨hK,hLeftPointer,hRightPointer,hDestination,hPower,hTree,hZero,hOne,hNine,hTwo⟩
  have hBound:=h.bound
  have hk : k<P-1:=by omega
  have hLargerLeft : k+1 ≤ 2*k+1:=by omega
  have hLargerRight : k+1 ≤ 2*k+2:=by omega
  have hLeftBound : 2*k+1<2*P-1:=by omega
  have hRightBound : 2*k+2<2*P-1:=by omega
  have hLeft : Boundary prepared.memory (treeBase+9*(2*k+1)) (nodeRecord P xs (2*k+1)):=by
    rw [hPreparedMemory]
    exact h.boundaries (2*k+1) hLargerLeft hLeftBound
  have hRight : Boundary prepared.memory (treeBase+9*(2*k+2)) (nodeRecord P xs (2*k+2)):=by
    rw [hPreparedMemory]
    exact h.boundaries (2*k+2) hLargerRight hRightBound
  obtain ⟨c,hCall,hFetch,hMemory,hBoundary,hOutside,hI,hReal⟩:=
    parent_in_caller (header++prepareCode) [.halt] (.copy 0 0 6) prepared hpcPrepared
      (treeBase+9*(2*k+1)) (treeBase+9*(2*k+2)) (treeBase+9*k)
      (nodeRecord P xs (2*k+1)) (nodeRecord P xs (2*k+2))
      hLeftPointer hRightPointer hDestination hLeft hRight
  rw [←parent_embed] at hCall hFetch
  have hReturn:=return_execute c hFetch
  have hAll : execute parentLoopProgram 27 s=some {c with pc:=6}:=by
    rw [show (27:ℕ)=10+(16+1) by decide,execute_add,hPrep,Option.bind_some,
      execute_add,hCall,Option.bind_some]
    exact hReturn
  have hNewMemory := hMemory
  rw [hPreparedMemory] at hNewMemory
  have hNewBoundary : Boundary c.memory (treeBase+9*k) (nodeRecord P xs k):=by
    rw [node_internal P xs k hk]
    exact hBoundary
  have hBoundaries : Boundaries P xs treeBase k c.memory:=by
    intro i hi hTop
    by_cases hEq : i=k
    · simpa only [hEq] using hNewBoundary
    · have hOld:=h.boundaries i (by omega) hTop
      rw [hNewMemory]
      exact boundary_put _ _ _ _ _ _ _ hOld (Or.inl (by omega))
  have hData : Data P xs treeBase k {c with pc:=6}:={
    power:=(hI 114481 (Or.inr (by decide))).trans hPower
    tree_base:=(hI 114483 (Or.inr (by decide))).trans hTree
    counter:=(hI 114490 (Or.inr (by decide))).trans hK
    zero:=(hI 114484 (Or.inr (by decide))).trans hZero
    one:=(hI 114485 (Or.inr (by decide))).trans hOne
    nine:=(hI 114487 (Or.inr (by decide))).trans hNine
    two:=(hI 114494 (Or.inr (by decide))).trans hTwo
    bound:=by omega
    boundaries:=hBoundaries}
  refine ⟨{c with pc:=6},hAll,rfl,hData,?_,?_⟩
  · intro a ha
    exact (hOutside a ha).trans (congrFun hPreparedMemory a)
  · intro f i a b hCell
    change Cell c.memory (treeBase+9*i) f a b
    rw [hNewMemory]
    exact cell_put_node _ treeBase i k f a b _ _ _ hCell

end NLAFastL1TreeParentLoopStep
end
