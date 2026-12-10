module

public import SpectralRegularisation.Implementation.FastL1TreeConstructorParentWork

@[expose] public section

/-! One fixed complete tree constructor from ordinary stored records.
There is no supplied tree/table/trace premise. The node model and empty
dynamic cells are constructed by the executed zero/leaf/parent programs. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeConstructorRoot
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1TopTwoCellData NLAFastL1TreeParentLoopData NLAFastL1TreeConstructorProgram
  NLAFastL1TreeConstructorZero NLAFastL1TreeConstructorLeaf NLAFastL1TreeConstructorParent

theorem constructorProgram_correct (xs : List Record) (P source treeBase : ℕ) (s : MachineState)
    (hp : s.pc=0) (hParams : Params xs.length P source treeBase s) (hSize : xs.length ≤ P)
    (hRead : ReadsRows s.memory source xs)
    (hSep : treeBase+9*(2*P-1) ≤ source ∨ source+3*xs.length ≤ treeBase) :
    ∃ ticks final,execute constructorProgram ticks s=some final ∧ Halted constructorProgram final ∧
      Params xs.length P source treeBase final ∧ ReadsRows final.memory source xs ∧
      Boundaries P xs treeBase 0 final.memory ∧
      (∀ (f : ℕ → ℝ) i,i<2*P-1 → Cell final.memory (treeBase+9*i) f none none) ∧
      (∀ a,a<treeBase ∨ treeBase+9*(2*P-1) ≤ a → final.memory a=s.memory a) ∧
      (∀ i,KeptIndex i → final.indices i=s.indices i) ∧
      (∀ i,5 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 100*P+14*xs.length+46 := by
  obtain ⟨tz,z,heZero,hpcZero,hParamsZero,hReadZero,hZero,hOutsideZero,hIZero,hRZero,htZero⟩:=
    zero_stage_correct xs P source treeBase s hp hParams hRead hSep
  obtain ⟨tl,l,heLeaf,hpcLeaf,hParamsLeaf,hReadLeaf,hLeaves,hCells,hOutsideLeaf,hILeaf,hRLeaf,htLeaf⟩:=
    leaf_stage_correct xs P source treeBase z hpcZero hParamsZero hSize hReadZero hZero hSep
  obtain ⟨tp,final,heParent,hHalt,hParamsFinal,hReadFinal,hBoundaries,hEmpty,hOutsideParent,hIParent,hRParent,htParent⟩:=
    parent_stage_correct xs P source treeBase l hpcLeaf hParamsLeaf hReadLeaf hLeaves hCells hSep
  refine ⟨tz+tl+tp,final,?_,hHalt,hParamsFinal,hReadFinal,hBoundaries,hEmpty,?_,?_,?_,?_⟩
  · rw [show tz+tl+tp=tz+(tl+tp) by omega,execute_add,heZero,Option.bind_some,
      execute_add,heLeaf,Option.bind_some]
    exact heParent
  · intro a ha
    exact (hOutsideParent a ha).trans ((hOutsideLeaf a ha).trans (hOutsideZero a ha))
  · intro i hi
    exact (hIParent i hi).trans ((hILeaf i hi).trans (hIZero i hi))
  · intro i hi
    exact (hRParent i hi).trans ((hRLeaf i (by omega)).trans (hRZero i (by omega)))
  · omega

end NLAFastL1TreeConstructorRoot
end
