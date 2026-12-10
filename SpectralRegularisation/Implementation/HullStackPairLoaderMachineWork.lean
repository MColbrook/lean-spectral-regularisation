module

public import SpectralRegularisation.Implementation.NaturalDecoderWork
public import SpectralRegularisation.Implementation.HullWordStackWork

@[expose] public section

noncomputable section

set_option maxRecDepth 8192

namespace NLAHullStackPairLoaderMachine

open DeterministicSpectralRegularisation NLANaturalDecoder NLAHullWordStack

def firstPrefix : Program := [
  .indexLiteral 177 1 1,.indexLiteral 178 2 2,
  .indexSub 183 170 178 3,.indexMul 183 183 178 4,
  .indexAdd 181 171 183 5,.read 0 181 6,
  .indexAdd 181 181 177 7,.read 225 181 8]

def middle : Program := [
  .indexAdd 160 1 186 28,.indexAdd 181 181 177 29,
  .read 0 181 30,.indexAdd 181 181 177 31,.read 226 181 32]

def secondAfter : Program := [.indexAdd 162 172 186 52,.halt]

def firstAfter : Program := middle ++ decoderProgram.map
  (relocateInstruction 32 (.indexAdd 161 1 186 51)) ++ secondAfter

/-- Two ordinary memory loads followed by the checked integer-word decoder.
    Input170 is the stack length,171 its base,172 the current natural index.
    No conversion from a real word to an index is assumed as an instruction. -/
def loaderProgram : Program := embedProgram firstPrefix decoderProgram firstAfter (.indexLiteral 186 0 27)

def secondBefore : Program := firstPrefix ++ decoderProgram.map
  (relocateInstruction 8 (.indexLiteral 186 0 27)) ++ middle

theorem secondBefore_length : secondBefore.length = 32 := by decide
theorem loaderProgram_length : loaderProgram.length = 53 := by decide

theorem loaderProgram_as_second : loaderProgram =
    embedProgram secondBefore decoderProgram secondAfter (.indexAdd 161 1 186 51) := by rfl

def firstReady (s : MachineState) : MachineState :=
  let offset := (s.indices 170-2)*2
  let address := s.indices 171+offset
  let ix := Function.update s.indices 177 1
  let ix := Function.update ix 178 2
  let ix := Function.update ix 183 offset
  let ix := Function.update ix 181 (address+1)
  {s with
    pc := 8
    indices := ix
    registers := Function.update (Function.update s.registers 0 (s.memory address))
      225 (s.memory (address+1))}

theorem firstReady_execute (s : MachineState) (hpc : s.pc = 0) :
    execute loaderProgram 8 s = some (firstReady s) := by
  simp [execute,step,loaderProgram,embedProgram,firstPrefix,hpc,firstReady]

def secondReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 186 0
  let ix := Function.update ix 160 (s.indices 1)
  let ix := Function.update ix 181 (s.indices 181+s.indices 177+s.indices 177)
  {s with
    pc := 32
    indices := ix
    registers := Function.update (Function.update s.registers 0 (s.memory (s.indices 181+s.indices 177)))
      226 (s.memory (s.indices 181+s.indices 177+s.indices 177))}

theorem secondReady_execute (s : MachineState) (hpc : s.pc = 26)
    (hFetch : loaderProgram[s.pc]? = some (.indexLiteral 186 0 27)) :
    execute loaderProgram 6 s = some (secondReady s) := by
  let started : MachineState := {s with pc := 27,indices := Function.update s.indices 186 0}
  have hFirst : execute loaderProgram 1 s = some started := by simp [execute,step,hFetch,started]
  have hRest : execute loaderProgram 5 started = some (secondReady s) := by
    simp [execute,step,loaderProgram,embedProgram,List.getElem?_append,decoderProgram_length,
      firstPrefix,firstAfter,middle,started,secondReady]
  rw [show 6 = 1+5 by decide,execute_add,hFirst,Option.bind_some]
  exact hRest

def loadedState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 161 (s.indices 1+s.indices 186)
  {s with pc := 52,indices := Function.update ix 162 (s.indices 172+s.indices 186)}

theorem loadedState_execute (s : MachineState) (hpc : s.pc = 50)
    (hFetch : loaderProgram[s.pc]? = some (.indexAdd 161 1 186 51)) :
    execute loaderProgram 2 s = some (loadedState s) := by
  let started : MachineState := {s with pc := 51,indices := Function.update s.indices 161 (s.indices 1+s.indices 186)}
  have hFirst : execute loaderProgram 1 s = some started := by simp [execute,step,hFetch,started]
  rw [show 2 = 1+1 by decide,execute_add,hFirst,Option.bind_some,loaderProgram_as_second]
  simp [execute,step,embedProgram,List.getElem?_append,secondBefore_length,decoderProgram_length,
    secondAfter,started,loadedState]

theorem loaderProgram_correct (a b : WordVertex) (rest : List WordVertex) (base current : ℕ)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hCount : initial.indices 170 = (b :: a :: rest).length)
    (hBase : initial.indices 171 = base) (hCurrent : initial.indices 172 = current)
    (hRep : StackRep initial.memory base (b :: a :: rest)) :
    ∃ steps final, execute loaderProgram steps initial = some final ∧ Halted loaderProgram final ∧
      final.pc = 52 ∧ final.indices 160 = a.1 ∧ final.indices 161 = b.1 ∧
      final.indices 162 = current ∧ final.registers 225 = a.2 ∧ final.registers 226 = b.2 ∧
      final.indices 177 = 1 ∧ final.indices 178 = 2 ∧ final.indices 186 = 0 ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → i ≠ 160 → i ≠ 161 → i ≠ 162 → i ≠ 177 → i ≠ 178 →
        i ≠ 181 → i ≠ 183 → i ≠ 186 → final.indices i = initial.indices i) ∧
      (∀ i, 4 ≤ i → i ≠ 225 → i ≠ 226 → final.registers i = initial.registers i) ∧
      steps ≤ 11*(Nat.clog 2 (a.1+1)+Nat.clog 2 (b.1+1))+34 := by
  have hDiff : initial.indices 170-2 = rest.length := by simp only [List.length_cons] at hCount; omega
  have hAIndex : initial.memory (base+2*rest.length) = (a.1 : ℝ) := hRep.1.2.1
  have hAWord : initial.memory (base+2*rest.length+1) = a.2 := hRep.1.2.2
  have hBIndex : initial.memory (base+2*(rest.length+1)) = (b.1 : ℝ) := hRep.2.1
  have hBWord : initial.memory (base+2*(rest.length+1)+1) = b.2 := hRep.2.2
  have hInput1 : (firstReady initial).registers 0 = (a.1 : ℝ) := by
    simpa [firstReady,hBase,hDiff,Nat.mul_comm 2] using hAIndex
  have hStart := firstReady_execute initial hpc
  obtain ⟨t1,s1,hRun1,hStop1,hPc1,hCost1,hDecoded1,hFuel1,hR01,hR11,hMem1,hIx1,hReg1⟩ :=
    decoderProgram_in_caller firstPrefix firstAfter (.indexLiteral 186 0 27) a.1 (firstReady initial) rfl hInput1
  change execute loaderProgram t1 (firstReady initial) = some s1 at hRun1
  change loaderProgram[s1.pc]? = some (.indexLiteral 186 0 27) at hStop1
  have hPc26 : s1.pc = 26 := by simpa [firstPrefix] using hPc1
  have hBridge := secondReady_execute s1 hPc26 hStop1
  have hFirstIx (i : ℕ) (hi : 5 ≤ i) (hi177 : i ≠ 177) (hi178 : i ≠ 178)
      (hi181 : i ≠ 181) (hi183 : i ≠ 183) : s1.indices i = initial.indices i := by
    rw [hIx1 i hi]
    simp [firstReady,Function.update_of_ne hi177,Function.update_of_ne hi178,
      Function.update_of_ne hi181,Function.update_of_ne hi183]
  have hFirstReg (i : ℕ) (hi : 4 ≤ i) (hi225 : i ≠ 225) : s1.registers i = initial.registers i := by
    rw [hReg1 i hi]
    simp [firstReady,Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne hi225]
  have hOne1 : s1.indices 177 = 1 := by simp [hIx1 177 (by omega),firstReady]
  have hTwo1 : s1.indices 178 = 2 := by simp [hIx1 178 (by omega),firstReady]
  have hAddress1 : s1.indices 181 = base+2*rest.length+1 := by
    simp [hIx1 181 (by omega),firstReady,hBase,hDiff,Nat.mul_comm 2]
  have hSavedA : s1.registers 225 = a.2 := by
    rw [hReg1 225 (by omega)]
    simpa [firstReady,hBase,hDiff,Nat.mul_comm 2] using hAWord
  have hInput2 : (secondReady s1).registers 0 = (b.1 : ℝ) := by
    simp [secondReady,hOne1,hAddress1,hMem1,firstReady]
    convert hBIndex using 1 <;> congr 1 <;> omega
  have hSavedB : (secondReady s1).registers 226 = b.2 := by
    simp [secondReady,hOne1,hAddress1,hMem1,firstReady]
    convert hBWord using 1 <;> congr 1 <;> omega
  obtain ⟨t2,s2,hRun2,hStop2,hPc2,hCost2,hDecoded2,hFuel2,hR02,hR12,hMem2,hIx2,hReg2⟩ :=
    decoderProgram_in_caller secondBefore secondAfter (.indexAdd 161 1 186 51) b.1 (secondReady s1)
      (by simp [secondReady,secondBefore_length]) hInput2
  rw [← loaderProgram_as_second] at hRun2 hStop2
  have hPc50 : s2.pc = 50 := by simpa [secondBefore_length] using hPc2
  have hFinish := loadedState_execute s2 hPc50 hStop2
  have hSecondIx (i : ℕ) (hi : 5 ≤ i) (hi160 : i ≠ 160) (hi177 : i ≠ 177) (hi178 : i ≠ 178)
      (hi181 : i ≠ 181) (hi183 : i ≠ 183) (hi186 : i ≠ 186) : s2.indices i = initial.indices i := by
    rw [hIx2 i hi]
    simp only [secondReady,Function.update_of_ne hi160,Function.update_of_ne hi181,Function.update_of_ne hi186]
    exact hFirstIx i hi hi177 hi178 hi181 hi183
  have hZero2 : s2.indices 186 = 0 := by simp [hIx2 186 (by omega),secondReady]
  have hSavedIndex : s2.indices 160 = a.1 := by simp [hIx2 160 (by omega),secondReady,hDecoded1]
  have hCurrent2 : s2.indices 172 = current :=
    (hSecondIx 172 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hCurrent
  have hTrace : execute loaderProgram (8+t1+6+t2+2) initial = some (loadedState s2) := by
    rw [execute_add,execute_add,execute_add,execute_add,hStart,Option.bind_some,hRun1,Option.bind_some,
      hBridge,Option.bind_some,hRun2,Option.bind_some]
    exact hFinish
  refine ⟨8+t1+6+t2+2,loadedState s2,hTrace,?_,rfl,?_,?_,?_,?_,?_,?_,?_,?_,
    hMem2.trans hMem1,?_,?_,by omega⟩
  · rw [loaderProgram_as_second]
    simp [Halted,loadedState,embedProgram,List.getElem?_append,secondBefore_length,decoderProgram_length,secondAfter]
  · simpa [loadedState] using hSavedIndex
  · simp [loadedState,hDecoded2,hZero2]
  · simp [loadedState,hCurrent2,hZero2]
  · change s2.registers 225 = a.2
    rw [hReg2 225 (by omega)]
    simpa [secondReady] using hSavedA
  · change s2.registers 226 = b.2
    exact (hReg2 226 (by omega)).trans hSavedB
  · simp [loadedState,hIx2 177 (by omega),secondReady,hOne1]
  · simp [loadedState,hIx2 178 (by omega),secondReady,hTwo1]
  · simpa [loadedState] using hZero2
  · intro i hi hi160 hi161 hi162 hi177 hi178 hi181 hi183 hi186
    simp only [loadedState,Function.update_of_ne hi161,Function.update_of_ne hi162]
    exact hSecondIx i hi hi160 hi177 hi178 hi181 hi183 hi186
  · intro i hi hi225 hi226
    change s2.registers i = initial.registers i
    rw [hReg2 i hi]
    simp only [secondReady,Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne hi226]
    exact hFirstReg i hi hi225

theorem loaderProgram_in_caller (before after : Program) (stop : Instruction)
    (a b : WordVertex) (rest : List WordVertex) (base current : ℕ)
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hCount : initial.indices 170 = (b :: a :: rest).length)
    (hBase : initial.indices 171 = base) (hCurrent : initial.indices 172 = current)
    (hRep : StackRep initial.memory base (b :: a :: rest)) :
    ∃ steps final, execute (embedProgram before loaderProgram after stop) steps initial = some final ∧
      (embedProgram before loaderProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+52 ∧ final.indices 160 = a.1 ∧ final.indices 161 = b.1 ∧
      final.indices 162 = current ∧ final.registers 225 = a.2 ∧ final.registers 226 = b.2 ∧
      final.indices 177 = 1 ∧ final.indices 178 = 2 ∧ final.indices 186 = 0 ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → i ≠ 160 → i ≠ 161 → i ≠ 162 → i ≠ 177 → i ≠ 178 →
        i ≠ 181 → i ≠ 183 → i ≠ 186 → final.indices i = initial.indices i) ∧
      (∀ i, 4 ≤ i → i ≠ 225 → i ≠ 226 → final.registers i = initial.registers i) ∧
      steps ≤ 11*(Nat.clog 2 (a.1+1)+Nat.clog 2 (b.1+1))+34 := by
  obtain ⟨t,final,hRun,hHalt,hPc,hA,hB,hC,hX,hY,hOne,hTwo,hZero,hMem,hIx,hReg,ht⟩ :=
    loaderProgram_correct a b rest base current {initial with pc := 0} rfl hCount hBase hCurrent hRep
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before loaderProgram after stop t {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨t,relocateState before.length final,hAll,
    embedProgram_halt_target before loaderProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hA,hB,hC,hX,hY,hOne,hTwo,hZero,hMem,hIx,hReg,ht⟩

theorem loaderProgram_bounded_clock (a b : WordVertex) (rest : List WordVertex) (base current m : ℕ)
    (ha : a.1 ≤ m) (hb : b.1 ≤ m)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hCount : initial.indices 170 = (b :: a :: rest).length)
    (hBase : initial.indices 171 = base) (hCurrent : initial.indices 172 = current)
    (hRep : StackRep initial.memory base (b :: a :: rest)) :
    ∃ steps final, execute loaderProgram steps initial = some final ∧ Halted loaderProgram final ∧
      final.indices 160 = a.1 ∧ final.indices 161 = b.1 ∧ final.indices 162 = current ∧
      final.registers 225 = a.2 ∧ final.registers 226 = b.2 ∧ final.memory = initial.memory ∧
      steps ≤ 22*Nat.clog 2 (m+1)+34 := by
  obtain ⟨t,final,hRun,hHalt,hPc,hA,hB,hC,hX,hY,hOne,hTwo,hZero,hMem,hIx,hReg,ht⟩ :=
    loaderProgram_correct a b rest base current initial hpc hCount hBase hCurrent hRep
  have h1 := Nat.clog_mono_right 2 (Nat.add_le_add_right ha 1)
  have h2 := Nat.clog_mono_right 2 (Nat.add_le_add_right hb 1)
  exact ⟨t,final,hRun,hHalt,hA,hB,hC,hX,hY,hMem,by omega⟩

end NLAHullStackPairLoaderMachine

end
