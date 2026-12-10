module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionLoopWork
public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionFramesWork

@[expose] public section

/-! Complete actual fixed139-code substitution from ordinary T/nu words.
All n, including zero, are covered. The only divisor condition is on those
input words; the loop itself computes every row of the unit upper basis. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitution
open DeterministicSpectralRegularisation NLAComplexSelectionMemory
  NLASeedTriangularSubstitutionProgram NLASeedTriangularSubstitutionColumns
  NLASeedTriangularSubstitutionLoop NLASeedTriangularSubstitutionFrames
  NLASeedTriangularSubstitutionInvariant
open scoped BigOperators

structure Result (initial final : MachineState) : Prop where
  lower : ∀ i j : Fin (initial.indices 101000),j < i →
    word final.memory (initial.indices 101003) (i.val*initial.indices 101000+j.val)=0
  diagonal : ∀ i : Fin (initial.indices 101000),
    word final.memory (initial.indices 101003) (i.val*initial.indices 101000+i.val)=1
  recurrence : ∀ i j : Fin (initial.indices 101000),i < j →
    (word initial.memory (initial.indices 101002) j.val-
      word initial.memory (initial.indices 101001) (i.val*initial.indices 101000+i.val))*
        word final.memory (initial.indices 101003) (i.val*initial.indices 101000+j.val)=
      ∑ k : Fin (initial.indices 101000),if i < k then
        word initial.memory (initial.indices 101001) (i.val*initial.indices 101000+k.val)*
          word final.memory (initial.indices 101003) (k.val*initial.indices 101000+j.val) else 0
  memory : ∀ x,(x < initial.indices 101003 ∨
      initial.indices 101003+2*(initial.indices 101000*initial.indices 101000) ≤ x) →
    (x < initial.indices 101004 ∨ initial.indices 101004+4 ≤ x) → final.memory x=initial.memory x
  indices : ∀ i,19 ≤ i → i < 101005 ∨ 101193 ≤ i → final.indices i=initial.indices i
  reals : ∀ i,26 ≤ i → final.registers i=initial.registers i

theorem substitutionProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hT : initial.indices 101001+2*(initial.indices 101000*initial.indices 101000) ≤ initial.indices 101003)
    (hV : initial.indices 101002+2*initial.indices 101000 ≤ initial.indices 101003)
    (hS : initial.indices 101003+2*(initial.indices 101000*initial.indices 101000) ≤ initial.indices 101004)
    (hDiv : ∀ i j : Fin (initial.indices 101000),i < j →
      word initial.memory (initial.indices 101002) j.val-
        word initial.memory (initial.indices 101001) (i.val*initial.indices 101000+i.val)≠0) :
    ∃ ticks final,execute substitutionProgram ticks initial=some final ∧ Halted substitutionProgram final ∧
      final.pc=138 ∧ ticks ≤ 200*(initial.indices 101000+1)^3 ∧ Result initial final := by
  obtain ⟨startTicks,ready,heStart,hStartClock,hReady⟩:=zero_start initial hp
  obtain ⟨loopTicks,final,heLoop,hh,hpc,hFinal,hLoopClock⟩:=
    outer_loop (initial.indices 101000) (initial.indices 101001) (initial.indices 101002)
      (initial.indices 101003) (initial.indices 101004) initial hT hV hS hDiv
      (initial.indices 101000) 0 ready (by omega) hReady
  have he:=NLAScalarTrialSelector.execute_trans substitutionProgram startTicks loopTicks initial ready final heStart heLoop
  have hf:=execution_frames _ initial final he
  have hw:=hFinal.words.complete
  refine ⟨startTicks+loopTicks,final,he,hh,hpc.trans halt_address,?_,⟨?_,?_,?_,hFinal.memory,hf.1,hf.2⟩⟩
  · have hc:=cubic_clock (initial.indices 101000)
    omega
  · intro i j hji
    exact (hw i j).1 hji
  · intro i
    exact (hw i i).2.1 rfl
  · intro i j hij
    exact (hw i j).2.2 hij

theorem Result.pc_transfer {initial final : MachineState} (h : Result initial final)
    (inputPC outputPC : ℕ) : Result {initial with pc:=inputPC} {final with pc:=outputPC} :=
  ⟨h.lower,h.diagonal,h.recurrence,h.memory,h.indices,h.reals⟩

theorem substitutionProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hp : initial.pc=before.length)
    (hT : initial.indices 101001+2*(initial.indices 101000*initial.indices 101000) ≤ initial.indices 101003)
    (hV : initial.indices 101002+2*initial.indices 101000 ≤ initial.indices 101003)
    (hS : initial.indices 101003+2*(initial.indices 101000*initial.indices 101000) ≤ initial.indices 101004)
    (hDiv : ∀ i j : Fin (initial.indices 101000),i < j →
      word initial.memory (initial.indices 101002) j.val-
        word initial.memory (initial.indices 101001) (i.val*initial.indices 101000+i.val)≠0) :
    ∃ ticks final,execute (embedProgram before substitutionProgram after stop) ticks initial=some final ∧
      (embedProgram before substitutionProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+138 ∧ ticks ≤ 200*(initial.indices 101000+1)^3 ∧ Result initial final := by
  obtain ⟨ticks,result,he,hh,hpc,hclock,hfinal⟩:=substitutionProgram_correct {initial with pc:=0} rfl hT hV hS hDiv
  have hstart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  have hembed:=embedProgram_execute before substitutionProgram after stop ticks {initial with pc:=0} result he
  rw [hstart] at hembed
  exact ⟨ticks,relocateState before.length result,hembed,
    embedProgram_halt_target before _ after stop result hh,congrArg (before.length+·) hpc,hclock,
    ⟨hfinal.lower,hfinal.diagonal,hfinal.recurrence,hfinal.memory,hfinal.indices,hfinal.reals⟩⟩

end NLASeedTriangularSubstitution
end
