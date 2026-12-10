module

public import SpectralRegularisation.Implementation.RootOldPoleDirectionProductsCallsWork

@[expose] public section

/-! Actual capture/allocation and exact Y transpose; source words come
from the initial memory and the ordinary borrowed transpose execution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleDirectionProductsPrelude
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLARootOldPoleDirectionProductsProgram
  NLARootOldPoleDirectionProductsCache NLARootOldPoleDirectionProductsState
  NLARootOldPoleDirectionProductsSSA

def preludeSources : List Program := [program saveAssignments,
  NLAOrdinaryRectangularTransposeProgram.transposeProgram]

structure Result (initial final : MachineState) : Prop where
  cache : Cache initial final
  frame : Frame (initial.indices 31)
    (initial.indices 31+2*(initial.indices 0*initial.indices 0)+4*initial.indices 0) initial final
  transpose_words : readMatrix final.memory (initial.indices 31) (initial.indices 0)=
    (NLARootOldPoleDirectionProducts.sourceY initial).transpose

theorem prelude_correct (initial : MachineState) (hp : initial.pc=0) (hn : 1 ≤ initial.indices 0)
    (hY : initial.indices 91089+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    ∃ ticks final,ChainExecution preludeSources initial ticks final ∧
      ticks ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock (initial.indices 0) (initial.indices 0)+39 ∧
      Result initial final := by
  obtain ⟨saved,heS,hhS,hCS,hFS,hMS,hInput⟩:=save_correct initial hp
  obtain ⟨ticks,final,he,hh,ht,hT⟩:=
    NLARootOldPoleDirectionProductsCalls.transpose_correct initial saved hn hCS hInput hY
  refine ⟨37+1+(ticks+1+0),final,?_,by omega,⟨hT.cache,hFS.trans hT.frame,?_⟩⟩
  · exact .cons _ _ initial saved final 37 _ heS hhS
      (.cons _ [] saved final final ticks 0 he hh (.nil final))
  · simpa only [hMS,NLARootOldPoleDirectionProducts.sourceY] using hT.matrix

end NLARootOldPoleDirectionProductsPrelude
end
