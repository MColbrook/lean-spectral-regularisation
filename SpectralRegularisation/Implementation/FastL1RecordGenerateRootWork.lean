module

public import SpectralRegularisation.Implementation.FastL1RecordGenerateLoopWork
public import SpectralRegularisation.Implementation.FastL1RecordGenerateFramesWork

@[expose] public section

/-! Complete ordinary paired-word record generator. Initial scratch is
arbitrary, all n including0 are supported, and each original label is
the exact generated Nat cast. The sole heap premise is span separation. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordGenerateRoot
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1RecordGenerateMachine NLAFastL1RecordGenerateMath NLAFastL1RecordGenerateData
  NLAFastL1RecordGenerateLoop

theorem generateProgram_correct (xOrder : Bool) (n source destination : ℕ) (sx sy : ℝ)
    (s : MachineState) (hp : s.pc=0) (hN : s.indices 114800=n)
    (hSource : s.indices 114801=source) (hDestination : s.indices 114802=destination)
    (hX : s.registers 20=sx) (hY : s.registers 21=sy)
    (hSep : destination+3*n ≤ source ∨ source+2*n ≤ destination) :
    ∃ ticks final,execute (generateProgram xOrder) ticks s=some final ∧ Halted (generateProgram xOrder) final ∧
      ReadsRows final.memory destination ((List.range n).map (makeRecord xOrder s.memory source sx sy)) ∧
      final.memory=writeRows s.memory destination ((List.range n).map (makeRecord xOrder s.memory source sx sy)) ∧
      (∀ a,a<2*n → final.memory (source+a)=s.memory (source+a)) ∧
      (∀ a,a<destination ∨ destination+3*n ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114803 ∨ 114812 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,6 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 18*n+10 := by
  let ready:=setupState s
  have hMemory : ready.memory=s.memory:=by simp [ready,setupState,run_memory]
  have hData : Data n source destination 0 sx sy s.memory ready := by
    refine {
      count:=?_
      position:=?_
      source_cur:=?_
      output_cur:=?_
      one:=?_
      two:=?_
      three:=?_
      original_label:=?_
      real_one:=?_
      sign_x:=?_
      sign_y:=?_
      bound:=by omega
      source_words:=?_}
    all_goals first
      | (intro a ha;rw [hMemory])
      | simp [ready,setupState,setupAssignments,run,applyAssignment,NLANaturalIndexCode.destination,value,hN,hSource,hDestination,hX,hY]
  obtain ⟨t,final,hRest,hHalt,hFinal,hMemFinal,ht⟩:=generation_suffix_correct n xOrder n source destination 0 sx sy s.memory ready
    (by omega) rfl hData hSep
  have hMem : final.memory=writeRows s.memory destination
      ((List.range n).map (makeRecord xOrder s.memory source sx sy)):=by
    simpa only [Nat.mul_zero,Nat.add_zero,hMemory,rowsFrom_zero_range] using hMemFinal
  have hAll : execute (generateProgram xOrder) (9+t) s=some final:=by
    rw [execute_add,setup_execute xOrder s hp,Option.bind_some]
    exact hRest
  obtain ⟨hI,hR⟩:=NLAFastL1RecordGenerateFrames.execution_frames xOrder s final (9+t) hAll
  refine ⟨9+t,final,hAll,hHalt,?_,hMem,hFinal.source_words,?_,hI,hR,by omega⟩
  · rw [hMem]
    exact readsRows_writeRows s.memory destination _
  · intro a ha
    rw [hMem]
    exact writeRows_outside s.memory destination _ a
      (by simpa only [List.length_map,List.length_range] using ha)

theorem generate_in_caller (before after : Program) (stop : Instruction) (xOrder : Bool)
    (n source destination : ℕ) (sx sy : ℝ) (s : MachineState) (hp : s.pc=before.length)
    (hN : s.indices 114800=n) (hSource : s.indices 114801=source)
    (hDestination : s.indices 114802=destination) (hX : s.registers 20=sx) (hY : s.registers 21=sy)
    (hSep : destination+3*n ≤ source ∨ source+2*n ≤ destination) :
    ∃ ticks final,execute (embedProgram before (generateProgram xOrder) after stop) ticks s=some final ∧
      (embedProgram before (generateProgram xOrder) after stop)[final.pc]?=some stop ∧
      ReadsRows final.memory destination ((List.range n).map (makeRecord xOrder s.memory source sx sy)) ∧
      final.memory=writeRows s.memory destination ((List.range n).map (makeRecord xOrder s.memory source sx sy)) ∧
      (∀ a,a<2*n → final.memory (source+a)=s.memory (source+a)) ∧
      (∀ a,a<destination ∨ destination+3*n ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114803 ∨ 114812 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,6 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 18*n+10 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,result,he,hh,hRead,hMem,hSourceF,hOut,hI,hR,ht⟩:=generateProgram_correct xOrder n source destination sx sy initial rfl
    hN hSource hDestination hX hY hSep
  have hStart : relocateState before.length initial=s:=by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hExec:=embedProgram_execute before (generateProgram xOrder) after stop t initial result he
  rw [hStart] at hExec
  exact ⟨t,relocateState before.length result,hExec,
    embedProgram_halt_target before (generateProgram xOrder) after stop result hh,hRead,hMem,hSourceF,hOut,hI,hR,ht⟩

end NLAFastL1RecordGenerateRoot
end
