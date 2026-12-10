module

public import SpectralRegularisation.Implementation.ZeroWordArrayWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Reuses the existing nine-instruction ordinary zero-array kernel,
with attribution to ZeroWordArrayWork. All low Nat inputs/scratch are
cached and restored by charged code; the whole tree arena starts empty. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeZero
open DeterministicSpectralRegularisation NLANaturalIndexCode

def prefixAssignments : List Assignment := [
  .literal 114452 0,.add 114460 0 114452,.add 114461 1 114452,
  .add 114462 2 114452,.add 114463 3 114452,.add 114464 16 114452,
  .add 0 114450 114452,.add 16 114451 114452]

def returnAssignments : List Assignment := [
  .add 0 114460 114452,.add 1 114461 114452,.add 2 114462 114452,
  .add 3 114463 114452,.add 16 114464 114452]

def treeZeroProgram : Program := embedProgram (code prefixAssignments 0)
  NLAZeroWordArray.zeroProgram (code returnAssignments 17++[.halt]) (.copy 0 0 17)

theorem program_length : treeZeroProgram.length=23 := by
  simp [treeZeroProgram,embedProgram,code_length,prefixAssignments,returnAssignments,
    NLAZeroWordArray.zeroProgram_length]

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute treeZeroProgram 8 s=some (run prefixAssignments s) := by
  have h:=code_execute prefixAssignments []
    (NLAZeroWordArray.zeroProgram.map (relocateInstruction 8 (.copy 0 0 17))++
      (code returnAssignments 17++[.halt])) s hp
  simpa only [treeZeroProgram,embedProgram,code_length,prefixAssignments,List.length_cons,
    List.length_nil,List.nil_append,List.append_assoc] using h

theorem treeZeroProgram_correct (count base : ℕ) (s : MachineState) (hp : s.pc=0)
    (hN : s.indices 114450=count) (hB : s.indices 114451=base) :
    ∃ ticks final,execute treeZeroProgram ticks s=some final ∧ Halted treeZeroProgram final ∧
      final.pc=22 ∧ (∀ i<count,final.memory (base+i)=0) ∧
      (∀ a,a<base ∨ base+count ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114450 ∨ 114470 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,1 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 4*count+19 := by
  let ready : MachineState:=run prefixAssignments s
  have hPc : ready.pc=(code prefixAssignments 0).length:=by
    simp [ready,run_pc,hp,code_length]
  have hn : ready.indices 0=count:=by
    simp [ready,prefixAssignments,run,applyAssignment,destination,value,hN]
  have hb : ready.indices 16=base:=by
    simp [ready,prefixAssignments,run,applyAssignment,destination,value,hB]
  obtain ⟨t,mid,hCall,hFetch,hMidPc,hInside,hOutside,hCount,hI,hR,ht⟩:=
    NLAZeroWordArray.zeroProgram_in_caller (code prefixAssignments 0)
      (code returnAssignments 17++[.halt]) (.copy 0 0 17) count base ready hPc hn hb
  change execute treeZeroProgram t ready=some mid at hCall
  have hZero : mid.indices 114452=0:=by
    rw [hI 114452 (by decide)]
    simp [ready,prefixAssignments,run,applyAssignment,destination,value]
  have hCache (i j : ℕ)
      (hij : (i,j)∈[(114460,0),(114461,1),(114462,2),(114463,3),(114464,16)]) :
      mid.indices i=s.indices j:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hij
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals rw [hI _ (by decide)]
    all_goals simp [ready,prefixAssignments,run,applyAssignment,destination,value]
  have hStop : execute treeZeroProgram 1 mid=some {mid with pc:=17}:=by
    simp only [treeZeroProgram] at hFetch ⊢
    simp [execute,step,hFetch]
  let before : Program:=code prefixAssignments 0++NLAZeroWordArray.zeroProgram.map
    (relocateInstruction 8 (.copy 0 0 17))
  have hBefore : before.length=17:=by
    simp [before,code_length,prefixAssignments,NLAZeroWordArray.zeroProgram_length]
  have hProgram : treeZeroProgram=before++code returnAssignments before.length++[.halt]:=by
    simp [treeZeroProgram,before,embedProgram,code_length,prefixAssignments,
      NLAZeroWordArray.zeroProgram_length,List.append_assoc]
  have hTail : execute treeZeroProgram 5 {mid with pc:=17}=
      some (run returnAssignments {mid with pc:=17}):=by
    have h:=code_execute returnAssignments before [.halt] {mid with pc:=17} (by simpa only [hBefore])
    rw [←hProgram] at h
    exact h
  let final : MachineState:=run returnAssignments {mid with pc:=17}
  have hAll : execute treeZeroProgram (8+t+(1+5)) s=some final:=by
    rw [show 8+t+(1+5)=8+(t+(1+5)) by omega,execute_add,setup_execute s hp,Option.bind_some]
    change execute treeZeroProgram (t+(1+5)) ready=some final
    rw [execute_add,hCall,Option.bind_some,execute_add,hStop,Option.bind_some]
    exact hTail
  have hFrame : ∀ i,i<114450 ∨ 114470 ≤ i → final.indices i=s.indices i:=by
    intro i hi
    by_cases h0 : i=0
    · subst i
      simpa [final,returnAssignments,run,applyAssignment,destination,value,hZero] using hCache 114460 0 (by simp)
    by_cases h1 : i=1
    · subst i
      simpa [final,returnAssignments,run,applyAssignment,destination,value,hZero] using hCache 114461 1 (by simp)
    by_cases h2 : i=2
    · subst i
      simpa [final,returnAssignments,run,applyAssignment,destination,value,hZero] using hCache 114462 2 (by simp)
    by_cases h3 : i=3
    · subst i
      simpa [final,returnAssignments,run,applyAssignment,destination,value,hZero] using hCache 114463 3 (by simp)
    by_cases h16 : i=16
    · subst i
      simpa [final,returnAssignments,run,applyAssignment,destination,value,hZero] using hCache 114464 16 (by simp)
    have hr : ∀ a∈returnAssignments,i≠destination a:=by
      intro a ha;simp [returnAssignments] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp [destination] <;> omega
    have hs : ∀ a∈prefixAssignments,i≠destination a:=by
      intro a ha;simp [prefixAssignments] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [destination] <;> omega
    exact (run_index_outside returnAssignments {mid with pc:=17} i hr).trans
      ((hI i (by omega)).trans (run_index_outside prefixAssignments s i hs))
  have hPcFinal : final.pc=22:=by simp [final,run_pc,returnAssignments]
  have hHalt : Halted treeZeroProgram final:=by
    simp [Halted,hPcFinal,treeZeroProgram,embedProgram,code,prefixAssignments,returnAssignments,
      NLAZeroWordArray.zeroProgram,relocateInstruction,instruction]
  refine ⟨8+t+(1+5),final,hAll,hHalt,hPcFinal,?_,?_,hFrame,?_,by omega⟩
  · intro i hi
    change (run returnAssignments {mid with pc:=17}).memory (base+i)=0
    rw [run_memory]
    exact hInside i hi
  · intro a ha
    change (run returnAssignments {mid with pc:=17}).memory a=s.memory a
    rw [run_memory,hOutside a ha]
    exact congrFun (run_memory prefixAssignments s) a
  · intro i hi
    change (run returnAssignments {mid with pc:=17}).registers i=s.registers i
    rw [run_reals,hR i hi]
    exact congrFun (run_reals prefixAssignments s) i

end NLAFastL1TreeZero
end
