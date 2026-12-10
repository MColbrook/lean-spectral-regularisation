module

public import SpectralRegularisation.Implementation.FastL1TreeConstructorLeafWork

@[expose] public section

/-! Actual final constructor stage: the derived leaf table becomes a
complete boundary table while all empty dynamic cells and external words
are retained. Reaching the embedded halt is the actual stopping condition. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeConstructorParent
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1TopTwoCellData NLAFastL1TreeParentLoopData NLAFastL1TreeConstructorProgram
  NLAFastL1TreeConstructorZero NLAFastL1TreeComponentCaller

theorem parent_stage_correct (xs : List Record) (P source treeBase : ℕ) (s : MachineState)
    (hp : s.pc=55) (hParams : Params xs.length P source treeBase s)
    (hRead : ReadsRows s.memory source xs) (hLeaves : Boundaries P xs treeBase (P-1) s.memory)
    (hEmpty : ∀ (f : ℕ → ℝ) i,i<2*P-1 → Cell s.memory (treeBase+9*i) f none none)
    (hSep : treeBase+9*(2*P-1) ≤ source ∨ source+3*xs.length ≤ treeBase) :
    ∃ ticks final,execute constructorProgram ticks s=some final ∧ Halted constructorProgram final ∧
      Params xs.length P source treeBase final ∧ ReadsRows final.memory source xs ∧
      Boundaries P xs treeBase 0 final.memory ∧
      (∀ (f : ℕ → ℝ) i,i<2*P-1 → Cell final.memory (treeBase+9*i) f none none) ∧
      (∀ a,a<treeBase ∨ treeBase+9*(2*P-1) ≤ a → final.memory a=s.memory a) ∧
      (∀ i,KeptIndex i → final.indices i=s.indices i) ∧
      (∀ i,5 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 28*(P-1)+7 := by
  obtain ⟨t,final,hCall,hFetch,hBoundaries,hOutside,hCells,hIP,hRP,hTime⟩:=
    parent_in_caller (constructorHeader++zeroCode++leafCode) [] .halt P treeBase xs s
      (by simpa only [List.length_append,header_length,zeroCode_length,leafCode_length] using hp)
      hParams.power hParams.tree_base hLeaves
  rw [←parent_embed] at hCall hFetch
  have hI : ∀ i,KeptIndex i → final.indices i=s.indices i:=by
    intro i hi
    exact hIP i (by simp only [KeptIndex] at hi;omega)
  have hParameters : Params xs.length P source treeBase final:={
    count:=(hI 114480 (by simp [KeptIndex])).trans hParams.count
    power:=(hI 114481 (by simp [KeptIndex])).trans hParams.power
    source:=(hI 114482 (by simp [KeptIndex])).trans hParams.source
    tree_base:=(hI 114483 (by simp [KeptIndex])).trans hParams.tree_base}
  refine ⟨t,final,hCall,hFetch,hParameters,?_,hBoundaries,?_,?_,hI,hRP,hTime⟩
  · intro i hi
    have hi' : i<3*xs.length:=by simpa only [recordsWords_length] using hi
    rw [hOutside (source+i) (by omega)]
    exact hRead i hi
  · intro f i hi
    exact hCells f i none none (hEmpty f i hi)
  · intro a ha
    exact hOutside a (by omega)

end NLAFastL1TreeConstructorParent
end
