module

public import SpectralRegularisation.Implementation.FastL1TreeConstructorZeroWork
public import SpectralRegularisation.Implementation.FastL1TreeLeafInitializationWork

@[expose] public section

/-! Actual second constructor stage derives every leaf boundary and
every empty dynamic cell from the preceding executed zeroing, including
padding. The complete source span and caller parameters remain intact. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeConstructorLeaf
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1TopTwoCellData NLAFastL1TreeParentLoopData NLAFastL1TreeLeafInitialization
  NLAFastL1TreeConstructorProgram NLAFastL1TreeConstructorZero NLAFastL1TreeComponentCaller

theorem leaf_stage_correct (xs : List Record) (P source treeBase : ℕ) (s : MachineState)
    (hp : s.pc=31) (hParams : Params xs.length P source treeBase s) (hSize : xs.length ≤ P)
    (hRead : ReadsRows s.memory source xs)
    (hZero : ∀ i<9*(2*P-1),s.memory (treeBase+i)=0)
    (hSep : treeBase+9*(2*P-1) ≤ source ∨ source+3*xs.length ≤ treeBase) :
    ∃ ticks final,execute constructorProgram ticks s=some final ∧ final.pc=55 ∧
      Params xs.length P source treeBase final ∧ ReadsRows final.memory source xs ∧
      Boundaries P xs treeBase (P-1) final.memory ∧
      (∀ (f : ℕ → ℝ) i,i<2*P-1 → Cell final.memory (treeBase+9*i) f none none) ∧
      (∀ a,a<treeBase ∨ treeBase+9*(2*P-1) ≤ a → final.memory a=s.memory a) ∧
      (∀ i,KeptIndex i → final.indices i=s.indices i) ∧
      (∀ i,3 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 14*xs.length+11 := by
  have hLeafSep : treeBase+9*(P-1)+9*xs.length ≤ source ∨
      source+3*xs.length ≤ treeBase+9*(P-1):=by omega
  obtain ⟨t,c,hCall,hFetch,hMemory,hReadFinal,hOutside,hIL,hRL,hTime⟩:=
    leaf_in_caller (constructorHeader++zeroCode) parentCode (.copy 0 0 55) xs source treeBase P s
      (by simpa only [List.length_append,header_length,zeroCode_length] using hp)
      hParams.count hParams.power hParams.source hParams.tree_base hRead hLeafSep
  rw [←leaf_embed] at hCall hFetch
  have hReturn:=leaf_return_execute c hFetch
  let final : MachineState:={c with pc:=55}
  have hAll : execute constructorProgram (t+1) s=some final:=by
    rw [execute_add,hCall,Option.bind_some]
    exact hReturn
  have hI : ∀ i,KeptIndex i → final.indices i=s.indices i:=by
    intro i hi
    exact hIL i (by simp only [KeptIndex] at hi;omega)
  have hParameters : Params xs.length P source treeBase final:={
    count:=(hI 114480 (by simp [KeptIndex])).trans hParams.count
    power:=(hI 114481 (by simp [KeptIndex])).trans hParams.power
    source:=(hI 114482 (by simp [KeptIndex])).trans hParams.source
    tree_base:=(hI 114483 (by simp [KeptIndex])).trans hParams.tree_base}
  refine ⟨t+1,final,hAll,rfl,hParameters,hReadFinal,
    leaf_boundaries_of_zero s.memory final.memory P treeBase xs hZero hMemory,?_,?_,hI,hRL,by omega⟩
  · intro f i hi
    exact leaf_cells_of_zero s.memory final.memory P treeBase xs hZero hMemory f i hi
  · intro a ha
    exact hOutside a (by omega)

end NLAFastL1TreeConstructorLeaf
end
