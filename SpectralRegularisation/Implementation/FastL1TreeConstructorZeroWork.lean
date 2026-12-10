module

public import SpectralRegularisation.Implementation.FastL1TreeConstructorProgramWork
public import SpectralRegularisation.Implementation.FastL1TreeComponentCallerWork

@[expose] public section

/-! Actual first construction stage. It derives the complete zero-word
invariant while preserving the ordinary source record span and parameters. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeConstructorZero
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1TreeConstructorProgram NLAFastL1TreeComponentCaller

structure Params (n P sourceBase treeBase : ℕ) (s : MachineState) : Prop where
  count : s.indices 114480=n
  power : s.indices 114481=P
  source : s.indices 114482=sourceBase
  tree_base : s.indices 114483=treeBase

def KeptIndex (i : ℕ) : Prop:=i<114450 ∨ (114480 ≤ i ∧ i<114484) ∨ 114500 ≤ i

theorem zero_stage_correct (xs : List Record) (P source treeBase : ℕ) (s : MachineState)
    (hp : s.pc=0) (hParams : Params xs.length P source treeBase s)
    (hRead : ReadsRows s.memory source xs)
    (hSep : treeBase+9*(2*P-1) ≤ source ∨ source+3*xs.length ≤ treeBase) :
    ∃ ticks final,execute constructorProgram ticks s=some final ∧ final.pc=31 ∧
      Params xs.length P source treeBase final ∧ ReadsRows final.memory source xs ∧
      (∀ i<9*(2*P-1),final.memory (treeBase+i)=0) ∧
      (∀ a,a<treeBase ∨ treeBase+9*(2*P-1) ≤ a → final.memory a=s.memory a) ∧
      (∀ i,KeptIndex i → final.indices i=s.indices i) ∧
      (∀ i,1 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 36*(2*P-1)+28 := by
  let ready : MachineState:=run setupAssignments s
  have hpcReady : ready.pc=constructorHeader.length:=by
    simp [ready,run_pc,hp,header_length,setupAssignments]
  have hValues:=setup_values P treeBase s hParams.power hParams.tree_base
  obtain ⟨t,z,hZero,hFetch,hInside,hOutside,hIZ,hRZ,hTime⟩:=
    zero_in_caller constructorHeader (leafCode++parentCode) (.copy 0 0 31)
      (9*(2*P-1)) treeBase ready hpcReady hValues.1 hValues.2
  rw [←zero_embed] at hZero hFetch
  have hReturn:=zero_return_execute z hFetch
  let final : MachineState:={z with pc:=31}
  have hAll : execute constructorProgram (8+t+1) s=some final:=by
    rw [show 8+t+1=8+(t+1) by omega,execute_add,setup_execute s hp,Option.bind_some]
    change execute constructorProgram (t+1) ready=some final
    rw [execute_add,hZero,Option.bind_some]
    exact hReturn
  have hI : ∀ i,KeptIndex i → final.indices i=s.indices i:=by
    intro i hi
    have hKeep : i<114450 ∨ 114470 ≤ i:=by simp only [KeptIndex] at hi;omega
    exact (hIZ i hKeep).trans (setup_index_frame s i (by simp only [KeptIndex] at hi;omega))
  have hParameters : Params xs.length P source treeBase final:={
    count:=(hI 114480 (by simp [KeptIndex])).trans hParams.count
    power:=(hI 114481 (by simp [KeptIndex])).trans hParams.power
    source:=(hI 114482 (by simp [KeptIndex])).trans hParams.source
    tree_base:=(hI 114483 (by simp [KeptIndex])).trans hParams.tree_base}
  have hOut : ∀ a,a<treeBase ∨ treeBase+9*(2*P-1) ≤ a → final.memory a=s.memory a:=by
    intro a ha
    exact (hOutside a ha).trans (congrFun (run_memory setupAssignments s) a)
  refine ⟨8+t+1,final,hAll,rfl,hParameters,?_,hInside,hOut,hI,?_,by omega⟩
  · intro i hi
    have hi' : i<3*xs.length:=by simpa only [recordsWords_length] using hi
    rw [hOut (source+i) (by omega)]
    exact hRead i hi
  · intro i hi
    exact (hRZ i hi).trans (congrFun (run_reals setupAssignments s) i)

end NLAFastL1TreeConstructorZero
end
