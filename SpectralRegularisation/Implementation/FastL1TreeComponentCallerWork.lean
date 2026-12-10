module

public import SpectralRegularisation.Implementation.FastL1TreeZeroWork
public import SpectralRegularisation.Implementation.FastL1TreeLeafRootWork
public import SpectralRegularisation.Implementation.FastL1TreeParentRootWork

@[expose] public section

/-! Actual caller bridges for the three whole construction components.
The metadata and clocks come from the already checked executed programs. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeComponentCaller
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1TreeLeafMemory NLAFastL1TreeParentLoopData NLAFastL1TopTwoCellData

theorem zero_in_caller (before after : Program) (stop : Instruction)
    (count base : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (hN : s.indices 114450=count) (hB : s.indices 114451=base) :
    ∃ ticks final,execute (embedProgram before NLAFastL1TreeZero.treeZeroProgram after stop) ticks s=some final ∧
      (embedProgram before NLAFastL1TreeZero.treeZeroProgram after stop)[final.pc]?=some stop ∧
      (∀ i<count,final.memory (base+i)=0) ∧
      (∀ a,a<base ∨ base+count ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114450 ∨ 114470 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,1 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 4*count+19 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,result,he,hh,hpc,hZero,hOutside,hI,hR,ht⟩:=
    NLAFastL1TreeZero.treeZeroProgram_correct count base initial rfl hN hB
  have hStart : relocateState before.length initial=s:=by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hExec:=embedProgram_execute before NLAFastL1TreeZero.treeZeroProgram after stop t initial result he
  rw [hStart] at hExec
  exact ⟨t,relocateState before.length result,hExec,
    embedProgram_halt_target before NLAFastL1TreeZero.treeZeroProgram after stop result hh,
    hZero,hOutside,hI,hR,ht⟩

theorem leaf_in_caller (before after : Program) (stop : Instruction)
    (xs : List Record) (source treeBase P : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (hN : s.indices 114480=xs.length) (hP : s.indices 114481=P)
    (hS : s.indices 114482=source) (hB : s.indices 114483=treeBase)
    (hRead : ReadsRows s.memory source xs)
    (hSep : treeBase+9*(P-1)+9*xs.length ≤ source ∨ source+3*xs.length ≤ treeBase+9*(P-1)) :
    ∃ ticks final,execute (embedProgram before NLAFastL1TreeLeafLoopProgram.leafLoopProgram after stop) ticks s=some final ∧
      (embedProgram before NLAFastL1TreeLeafLoopProgram.leafLoopProgram after stop)[final.pc]?=some stop ∧
      final.memory=writeLeaves s.memory (treeBase+9*(P-1)) xs ∧ ReadsRows final.memory source xs ∧
      (∀ a,a<treeBase+9*(P-1) ∨ treeBase+9*(P-1)+9*xs.length ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114470 ∨ (114476 ≤ i ∧ i<114484) ∨ 114490 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,3 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 14*xs.length+10 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,result,he,hh,hpc,hMemory,hBoundaries,hReads,hOutside,hI,hR,ht⟩:=
    NLAFastL1TreeLeafRoot.leafLoopProgram_correct xs source treeBase P initial rfl hN hP hS hB hRead hSep
  have hStart : relocateState before.length initial=s:=by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hExec:=embedProgram_execute before NLAFastL1TreeLeafLoopProgram.leafLoopProgram after stop t initial result he
  rw [hStart] at hExec
  exact ⟨t,relocateState before.length result,hExec,
    embedProgram_halt_target before NLAFastL1TreeLeafLoopProgram.leafLoopProgram after stop result hh,
    hMemory,hReads,hOutside,hI,hR,ht⟩

theorem parent_in_caller (before after : Program) (stop : Instruction)
    (P treeBase : ℕ) (xs : List Record) (s : MachineState) (hp : s.pc=before.length)
    (hP : s.indices 114481=P) (hB : s.indices 114483=treeBase)
    (hLeaves : Boundaries P xs treeBase (P-1) s.memory) :
    ∃ ticks final,execute (embedProgram before NLAFastL1TreeParentLoopProgram.parentLoopProgram after stop) ticks s=some final ∧
      (embedProgram before NLAFastL1TreeParentLoopProgram.parentLoopProgram after stop)[final.pc]?=some stop ∧
      Boundaries P xs treeBase 0 final.memory ∧
      (∀ a,a<treeBase ∨ treeBase+9*(P-1) ≤ a → final.memory a=s.memory a) ∧
      (∀ (f : ℕ → ℝ) i a b,Cell s.memory (treeBase+9*i) f a b →
        Cell final.memory (treeBase+9*i) f a b) ∧
      (∀ i,i<114470 ∨ (114480 ≤ i ∧ i<114484) ∨ 114496 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,5 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 28*(P-1)+7 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,result,he,hh,hpc,hBoundaries,hOutside,hCells,hI,hR,ht⟩:=
    NLAFastL1TreeParentRoot.parentLoopProgram_correct P treeBase xs initial rfl hP hB hLeaves
  have hStart : relocateState before.length initial=s:=by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hExec:=embedProgram_execute before NLAFastL1TreeParentLoopProgram.parentLoopProgram after stop t initial result he
  rw [hStart] at hExec
  exact ⟨t,relocateState before.length result,hExec,
    embedProgram_halt_target before NLAFastL1TreeParentLoopProgram.parentLoopProgram after stop result hh,
    hBoundaries,hOutside,hCells,hI,hR,ht⟩

end NLAFastL1TreeComponentCaller
end
