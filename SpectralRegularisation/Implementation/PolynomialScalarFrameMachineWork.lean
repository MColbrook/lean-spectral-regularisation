module

public import SpectralRegularisation.Implementation.PolynomialTransformScalarWriterWork

@[expose] public section

/-! Actual eight-real-field stack payload, with arbitrary absolute stack base
kept in index1605 and relative cursor1590. No natural decoding of field data. -/

noncomputable section
set_option maxRecDepth 16384
namespace NLAPolynomialScalarFrameMachine

open DeterministicSpectralRegularisation
open NLAPolynomialTransformScalarWriter (writerProgram)

def readerProgram : Program := loadRowInstructions 0++[.halt]

theorem readerProgram_length : readerProgram.length = 17 := by simp [readerProgram,loadRowInstructions]

theorem reader_read (i : ℕ) (hi : i < 8) : readerProgram[2*i]? = some (.read i 3 (2*i+1)) := by
  interval_cases i <;> rfl

theorem reader_advance (i : ℕ) (hi : i < 8) :
    readerProgram[2*i+1]? = some (.indexAdd 3 3 2 (2*(i+1))) := by
  interval_cases i <;> rfl

theorem readerProgram_correct (s : MachineState) (hpc : s.pc = 0) (hOne : s.indices 2 = 1) :
    ∃ final, execute readerProgram 16 s = some final ∧ Halted readerProgram final ∧ final.pc = 16 ∧
      (∀ i < 8, final.registers i = s.memory (s.indices 3+i)) ∧
      final.memory = s.memory ∧ final.indices 3 = s.indices 3+8 ∧
      (∀ i, i ≠ 3 → final.indices i = s.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = s.registers i) := by
  have hIx : Function.update s.indices 3 (s.indices 3) = s.indices := by
    funext i
    by_cases h : i = 3 <;> simp [h]
  have hStart : loadRowPartial s 0 0 = s := by simpa [loadRowPartial,hIx] using
    (show {s with pc := 0} = s by rw [←hpc])
  have run := loadRowPartial_execution readerProgram s 0 8 hOne
    (by intro i hi;simpa using reader_read i hi)
    (by intro i hi;simpa using reader_advance i hi)
  rw [hStart] at run
  refine ⟨loadRowPartial s 0 8,run,?_,rfl,?_,rfl,?_,?_,?_⟩
  · rfl
  · intro i hi
    simp [loadRowPartial,hi]
  · simp [loadRowPartial]
  · intro i hi
    simp [loadRowPartial,Function.update_of_ne hi]
  · intro i hi
    simp [loadRowPartial,show ¬i < 8 by omega]

theorem readerProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc = before.length) (hOne : s.indices 2 = 1) :
    ∃ final, execute (embedProgram before readerProgram after stop) 16 s = some final ∧
      (embedProgram before readerProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+16 ∧ (∀ i < 8, final.registers i = s.memory (s.indices 3+i)) ∧
      final.memory = s.memory ∧ final.indices 3 = s.indices 3+8 ∧
      (∀ i, i ≠ 3 → final.indices i = s.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨final,hRun,hHalt,hPc,hWords,hMem,hPointer,hIx,hReal⟩ := readerProgram_correct {s with pc := 0} rfl hOne
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before readerProgram after stop 16 {s with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length final,hAll,
    embedProgram_halt_target before readerProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hWords,hMem,hPointer,hIx,hReal⟩

def savePrefix : Program := [
  .indexAdd 1400 1605 1590 1,.indexLiteral 1593 8 2,
  .copy 0 32 3,.copy 1 33 4,.copy 2 34 5,.copy 3 35 6,
  .copy 4 36 7,.copy 5 37 8,.copy 6 38 9,.copy 7 39 10]
def saveFinish : Instruction := .indexAdd 1590 1590 1593 30
def saveProgram : Program := embedProgram savePrefix writerProgram [.halt] saveFinish

def saveReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1400 (s.indices 1605+s.indices 1590)
  let ix := Function.update ix 1593 8
  let re := Function.update s.registers 0 (s.registers 32)
  let re := Function.update re 1 (s.registers 33)
  let re := Function.update re 2 (s.registers 34)
  let re := Function.update re 3 (s.registers 35)
  let re := Function.update re 4 (s.registers 36)
  let re := Function.update re 5 (s.registers 37)
  let re := Function.update re 6 (s.registers 38)
  {s with pc := 10,indices := ix,registers := Function.update re 7 (s.registers 39)}
def saved (s : MachineState) : MachineState :=
  {s with pc := 30,indices := Function.update s.indices 1590 (s.indices 1590+s.indices 1593)}

theorem saveProgram_length : saveProgram.length = 31 := by
  simp [saveProgram,embedProgram,savePrefix,NLAPolynomialTransformScalarWriter.writerProgram_length]

theorem saveReady_execute (s : MachineState) (hpc : s.pc = 0) :
    execute saveProgram 10 s = some (saveReady s) := by
  simp [execute,step,saveProgram,embedProgram,savePrefix,hpc,saveReady]

theorem saved_execute (s : MachineState) (hFetch : saveProgram[s.pc]? = some saveFinish) :
    execute saveProgram 1 s = some (saved s) := by simp [execute,step,hFetch,saveFinish,saved]

theorem saved_halted (s : MachineState) : Halted saveProgram (saved s) := by
  have hLen : (savePrefix++writerProgram.map (relocateInstruction savePrefix.length saveFinish)).length = 30 := by
    simp [savePrefix,NLAPolynomialTransformScalarWriter.writerProgram_length]
  change (savePrefix++writerProgram.map (relocateInstruction savePrefix.length saveFinish)++[.halt])[30]? = some .halt
  rw [List.getElem?_append_right (by rw [hLen]),hLen,Nat.sub_self]
  rfl

theorem saveProgram_correct (initial : MachineState) (hpc : initial.pc = 0) :
    ∃ final, execute saveProgram 30 initial = some final ∧ Halted saveProgram final ∧ final.pc = 30 ∧
      final.indices 1590 = initial.indices 1590+8 ∧
      (∀ i < 8, final.memory (initial.indices 1605+initial.indices 1590+i) = initial.registers (32+i)) ∧
      (∀ x, x < initial.indices 1605+initial.indices 1590 ∨ initial.indices 1605+initial.indices 1590+8 ≤ x →
        final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → i ≠ 1590 → i ≠ 1593 → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨v,ew,sw,pcW,regW,cellsW,memW,ixW⟩ :=
    NLAPolynomialTransformScalarWriter.writerProgram_in_caller savePrefix [.halt] saveFinish
      (saveReady initial) (by simp [saveReady,savePrefix])
  change execute saveProgram 19 (saveReady initial) = some v at ew
  change saveProgram[v.pc]? = some saveFinish at sw
  have e0 := saveReady_execute initial hpc
  have e1 := saved_execute v sw
  have run0 := NLAScalarTrialSelector.execute_trans _ 10 19 initial _ v e0 ew
  have run1 := NLAScalarTrialSelector.execute_trans _ (10+19) 1 initial v _ run0 e1
  have cursor : v.indices 1590 = initial.indices 1590 := by simpa [saveReady] using ixW 1590 (by decide) (by decide) (by decide)
  have eight : v.indices 1593 = 8 := by simpa [saveReady] using ixW 1593 (by decide) (by decide) (by decide)
  refine ⟨saved v,run1,saved_halted v,rfl,?_,?_,memW,?_,?_⟩
  · simp [saved,cursor,eight]
  · intro i hi
    have h := cellsW i hi
    interval_cases i <;> simpa [saved,saveReady] using h
  · intro i hi hi1590 hi1593
    simp only [saved,Function.update_of_ne hi1590]
    rw [ixW i (by omega) (by omega) (by omega)]
    simp [saveReady,Function.update_of_ne hi1593,Function.update_of_ne (by omega : i ≠ 1400)]
  · intro i hi
    change v.registers i = initial.registers i
    rw [congrFun regW i]
    simp [saveReady,Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : i ≠ 1),
      Function.update_of_ne (by omega : i ≠ 2),Function.update_of_ne (by omega : i ≠ 3),
      Function.update_of_ne (by omega : i ≠ 4),Function.update_of_ne (by omega : i ≠ 5),
      Function.update_of_ne (by omega : i ≠ 6),Function.update_of_ne (by omega : i ≠ 7)]

def restorePrefix : Program := [
  .indexLiteral 1593 8 1,.indexSub 1594 1590 1593 2,
  .indexAdd 3 1605 1594 3,.indexLiteral 2 1 4]
def restoreTail : Program := [
  .copy 33 1 22,.copy 34 2 23,.copy 35 3 24,.copy 36 4 25,
  .copy 37 5 26,.copy 38 6 27,.copy 39 7 28,
  .indexSub 1590 1590 1593 29,.halt]
def restoreProgram : Program := embedProgram restorePrefix readerProgram restoreTail (.copy 32 0 21)

def restoreReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1593 8
  let ix := Function.update ix 1594 (s.indices 1590-8)
  let ix := Function.update ix 3 (s.indices 1605+(s.indices 1590-8))
  {s with pc := 4,indices := Function.update ix 2 1}
def restored (s : MachineState) : MachineState :=
  let re := Function.update s.registers 32 (s.registers 0)
  let re := Function.update re 33 (s.registers 1)
  let re := Function.update re 34 (s.registers 2)
  let re := Function.update re 35 (s.registers 3)
  let re := Function.update re 36 (s.registers 4)
  let re := Function.update re 37 (s.registers 5)
  let re := Function.update re 38 (s.registers 6)
  {s with
    pc := 29
    registers := Function.update re 39 (s.registers 7)
    indices := Function.update s.indices 1590 (s.indices 1590-s.indices 1593)}

theorem restoreProgram_length : restoreProgram.length = 30 := by
  simp [restoreProgram,embedProgram,restorePrefix,restoreTail,readerProgram_length]

theorem restoreReady_execute (s : MachineState) (hpc : s.pc = 0) :
    execute restoreProgram 4 s = some (restoreReady s) := by
  simp [execute,step,restoreProgram,embedProgram,restorePrefix,hpc,restoreReady]

theorem restoreTail_instruction (i : ℕ) : restoreProgram[21+i]? = restoreTail[i]? := by
  have hLen : (restorePrefix++readerProgram.map (relocateInstruction restorePrefix.length (.copy 32 0 21))).length = 21 := by
    simp [restorePrefix,readerProgram_length]
  unfold restoreProgram embedProgram
  rw [List.getElem?_append_right (by rw [hLen];omega),hLen,Nat.add_sub_cancel_left]

theorem restored_execute (s : MachineState) (hFetch : restoreProgram[s.pc]? = some (.copy 32 0 21)) :
    execute restoreProgram 9 s = some (restored s) := by
  have h0 := restoreTail_instruction 0
  have h1 := restoreTail_instruction 1
  have h2 := restoreTail_instruction 2
  have h3 := restoreTail_instruction 3
  have h4 := restoreTail_instruction 4
  have h5 := restoreTail_instruction 5
  have h6 := restoreTail_instruction 6
  have h7 := restoreTail_instruction 7
  simp [execute,step,hFetch,h0,h1,h2,h3,h4,h5,h6,h7,restoreTail,restored]

theorem restored_halted (s : MachineState) : Halted restoreProgram (restored s) := by
  have h := restoreTail_instruction 8
  simpa [Halted,restored,restoreTail] using h

theorem restoreProgram_correct (initial : MachineState) (hpc : initial.pc = 0) (hCursor : 8 ≤ initial.indices 1590) :
    ∃ final, execute restoreProgram 29 initial = some final ∧ Halted restoreProgram final ∧ final.pc = 29 ∧
      final.indices 1590 = initial.indices 1590-8 ∧ final.memory = initial.memory ∧
      (∀ i < 8, final.registers (32+i) = initial.memory (initial.indices 1605+initial.indices 1590-8+i)) ∧
      (∀ i, 1500 ≤ i → i ≠ 1590 → i ≠ 1593 → i ≠ 1594 → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → (i < 32 ∨ 40 ≤ i) → final.registers i = initial.registers i) := by
  obtain ⟨v,er,sr,pcR,wordsR,memR,ptrR,ixR,regR⟩ :=
    readerProgram_in_caller restorePrefix restoreTail (.copy 32 0 21) (restoreReady initial)
      (by simp [restoreReady,restorePrefix]) (by simp [restoreReady])
  change execute restoreProgram 16 (restoreReady initial) = some v at er
  change restoreProgram[v.pc]? = some (.copy 32 0 21) at sr
  have e0 := restoreReady_execute initial hpc
  have e1 := restored_execute v sr
  have run0 := NLAScalarTrialSelector.execute_trans _ 4 16 initial _ v e0 er
  have run1 := NLAScalarTrialSelector.execute_trans _ (4+16) 9 initial v _ run0 e1
  have cursor : v.indices 1590 = initial.indices 1590 := by simpa [restoreReady] using ixR 1590 (by decide)
  have eight : v.indices 1593 = 8 := by simpa [restoreReady] using ixR 1593 (by decide)
  have loaded (i : ℕ) (hi : i < 8) : v.registers i = initial.memory (initial.indices 1605+initial.indices 1590-8+i) := by
    have address : initial.indices 1605+(initial.indices 1590-8) = initial.indices 1605+initial.indices 1590-8 := by omega
    simpa [restoreReady,address] using wordsR i hi
  refine ⟨restored v,run1,restored_halted v,rfl,?_,memR,?_,?_,?_⟩
  · simp [restored,cursor,eight]
  · intro i hi
    have h := loaded i hi
    interval_cases i <;> simpa [restored] using h
  · intro i hi hi1590 hi1593 hi1594
    simp only [restored,Function.update_of_ne hi1590]
    rw [ixR i (by omega)]
    simp [restoreReady,Function.update_of_ne hi1593,Function.update_of_ne hi1594,
      Function.update_of_ne (by omega : i ≠ 2),Function.update_of_ne (by omega : i ≠ 3)]
  · intro i hi hout
    simp only [restored,Function.update_of_ne (by omega : i ≠ 32),Function.update_of_ne (by omega : i ≠ 33),
      Function.update_of_ne (by omega : i ≠ 34),Function.update_of_ne (by omega : i ≠ 35),
      Function.update_of_ne (by omega : i ≠ 36),Function.update_of_ne (by omega : i ≠ 37),
      Function.update_of_ne (by omega : i ≠ 38),Function.update_of_ne (by omega : i ≠ 39)]
    exact regR i hi

theorem saveProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hpc : initial.pc = before.length) :
    ∃ final, execute (embedProgram before saveProgram after stop) 30 initial = some final ∧
      (embedProgram before saveProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+30 ∧ final.indices 1590 = initial.indices 1590+8 ∧
      (∀ i < 8, final.memory (initial.indices 1605+initial.indices 1590+i) = initial.registers (32+i)) ∧
      (∀ x, x < initial.indices 1605+initial.indices 1590 ∨ initial.indices 1605+initial.indices 1590+8 ≤ x →
        final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → i ≠ 1590 → i ≠ 1593 → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨final,hRun,hHalt,hPc,hCursor,hWords,hMem,hIx,hReal⟩ := saveProgram_correct {initial with pc := 0} rfl
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before saveProgram after stop 30 {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length final,hAll,
    embedProgram_halt_target before saveProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hCursor,hWords,hMem,hIx,hReal⟩

theorem restoreProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hpc : initial.pc = before.length) (hCursor : 8 ≤ initial.indices 1590) :
    ∃ final, execute (embedProgram before restoreProgram after stop) 29 initial = some final ∧
      (embedProgram before restoreProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+29 ∧ final.indices 1590 = initial.indices 1590-8 ∧ final.memory = initial.memory ∧
      (∀ i < 8, final.registers (32+i) = initial.memory (initial.indices 1605+initial.indices 1590-8+i)) ∧
      (∀ i, 1500 ≤ i → i ≠ 1590 → i ≠ 1593 → i ≠ 1594 → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → (i < 32 ∨ 40 ≤ i) → final.registers i = initial.registers i) := by
  obtain ⟨final,hRun,hHalt,hPc,hCursorOut,hMem,hWords,hIx,hReal⟩ := restoreProgram_correct {initial with pc := 0} rfl hCursor
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before restoreProgram after stop 29 {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length final,hAll,
    embedProgram_halt_target before restoreProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hCursorOut,hMem,hWords,hIx,hReal⟩

end NLAPolynomialScalarFrameMachine
end
