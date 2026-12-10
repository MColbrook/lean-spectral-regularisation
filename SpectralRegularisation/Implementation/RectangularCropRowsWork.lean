module

public import SpectralRegularisation.Implementation.CoherentRealRegisterFrames1490Dependency

@[expose] public section

noncomputable section
namespace NLARectangularCropRows
open DeterministicSpectralRegularisation

/-- The raw source has `rows` rows of stride `stride`; each row contributes
`2*cols` ordinary real words to the contiguous destination. -/
def entryCode : Program := [
  .indexLiteral 1410 0 1, .indexLiteral 1411 0 2,
  .indexLiteral 1412 1 3, .indexLiteral 1413 2 4,
  .indexAdd 1414 1403 1411 5, .indexAdd 1415 1404 1411 6,
  .indexMul 1416 1402 1413 7, .indexMul 1417 1401 1413 8,
  .indexBranchLT 1410 1400 9 26,
  .indexAdd 0 1417 1411 10, .indexAdd 15 1414 1411 11,
  .indexAdd 16 1415 1411 12]

def suffix : Program := [
  .indexAdd 1415 1415 1417 25,
  .indexAdd 1410 1410 1412 8, .halt]

def cropProgram : Program := embedProgram entryCode copyWordsProgram suffix
  (.indexAdd 1414 1414 1416 24)

theorem cropProgram_length : cropProgram.length = 27 := rfl

theorem copyWords_halt_pc (s : MachineState) (h : Halted copyWordsProgram s) : s.pc = 11 := by
  have hlt : s.pc < 12 := by
    exact (List.getElem?_eq_some_iff.mp h).1
  interval_cases hp : s.pc <;> simp_all [Halted, copyWordsProgram]

def rowReady (s : MachineState) : MachineState := {s with
  pc := 12
  indices := Function.update (Function.update (Function.update s.indices 0 (s.indices 1417))
    15 (s.indices 1414)) 16 (s.indices 1415)}

def advanced (s : MachineState) : MachineState := {s with
  pc := 25
  indices := Function.update (Function.update s.indices 1414
    (s.indices 1414+s.indices 1416)) 1415 (s.indices 1415+s.indices 1417)}

theorem row_prepare (s : MachineState) (hp : s.pc = 9) (hz : s.indices 1411 = 0) :
    execute cropProgram 3 s = some (rowReady s) := by
  simp [execute,step,cropProgram,embedProgram,entryCode,copyWordsProgram,
    relocateInstruction,hp,hz,rowReady]

theorem row_advance (s : MachineState) (hp : s.pc = 23) :
    execute cropProgram 2 s = some (advanced s) := by
  simp [execute,step,cropProgram,embedProgram,entryCode,copyWordsProgram,suffix,
    relocateInstruction,hp,advanced]

theorem row_execute (words source destination : ℕ) (s : MachineState)
    (hp : s.pc = 9) (hz : s.indices 1411 = 0)
    (hw : s.indices 1417 = words) (hs : s.indices 1414 = source)
    (hd : s.indices 1415 = destination)
    (hSeparate : source+words ≤ destination ∨ destination+words ≤ source) :
    ∃ ticks final, execute cropProgram ticks s = some final ∧
      ticks ≤ 6*words+11 ∧ final.pc = 25 ∧
      (∀ j < words, final.memory (destination+j) = s.memory (source+j)) ∧
      (∀ x, x < destination ∨ destination+words ≤ x → final.memory x = s.memory x) ∧
      final.indices 1414 = source+s.indices 1416 ∧
      final.indices 1415 = destination+words ∧
      (∀ i, 1400 ≤ i → i ≠ 1414 → i ≠ 1415 → final.indices i = s.indices i) := by
  let ready : MachineState := {rowReady s with pc := 0}
  obtain ⟨t,result,he,hh,hWords,hMemory,hCount,hIndex,ht⟩ :=
    copyWordsProgram_correct words source destination ready rfl
      (by simp [ready,rowReady,hw]) (by simp [ready,rowReady,hs])
      (by simp [ready,rowReady,hd]) hSeparate.symm
  have hReady : relocateState entryCode.length ready = rowReady s := by
    rfl
  have heCopy := embedProgram_execute entryCode copyWordsProgram suffix
    (.indexAdd 1414 1414 1416 24) t ready result he
  change execute cropProgram t (relocateState entryCode.length ready) = _ at heCopy
  rw [hReady] at heCopy
  have hpCopy : (relocateState entryCode.length result).pc = 23 := by
    change 12+result.pc = 23
    rw [copyWords_halt_pc result hh]
  let final := advanced (relocateState entryCode.length result)
  refine ⟨3+t+2,final,?_,by omega,rfl,hWords,hMemory,?_,?_,?_⟩
  · rw [execute_add,execute_add,row_prepare s hp hz,Option.bind_some,
      heCopy,Option.bind_some,row_advance _ hpCopy]
  · have h14 := hIndex 1414 (by decide)
    have hStep := hIndex 1416 (by decide)
    simpa [final,advanced,ready,rowReady,relocateState,hs] using congrArg₂ (·+·) h14 hStep
  · have h15 := hIndex 1415 (by decide)
    have hWords' := hIndex 1417 (by decide)
    simpa [final,advanced,ready,rowReady,relocateState,hd,hw] using congrArg₂ (·+·) h15 hWords'
  · intro i hi h14 h15
    have hx := hIndex i (by omega)
    simpa [final,advanced,ready,rowReady,relocateState,h14,h15,
      show i ≠ 0 by omega,show i ≠ 15 by omega,show i ≠ 16 by omega] using hx

theorem row_end_le (rows stride cols r : ℕ) (hr : r < rows) (hc : cols ≤ stride) :
    2*r*stride+2*cols ≤ 2*rows*stride := by
  have h := Nat.mul_le_mul_right stride (show r+1 ≤ rows by omega)
  nlinarith

end NLARectangularCropRows

