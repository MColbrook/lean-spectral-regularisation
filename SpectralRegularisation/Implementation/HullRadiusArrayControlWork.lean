module

public import SpectralRegularisation.Implementation.HullEdgeRadiusIndicesWork
public import SpectralRegularisation.Implementation.RadiusEndpointBlockWriterWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192

namespace NLAHullRadiusArrayControl

open DeterministicSpectralRegularisation NLAHullWordStack NLAHullEdgeRadiusMachine
open NLARadiusEndpointBlockWriter

/-- High metadata caches195..199 remain outside both checked child routines.
    The only conversion of stored index words is the existing field-only decoder. -/
def arrayPrefix : Program := [
  .indexLiteral 192 0 1,.indexLiteral 194 1 2,.indexLiteral 200 2 3,
  .indexBranchLT 170 200 263 4,
  .indexAdd 140 197 192 5,.indexAdd 141 195 192 6,.indexAdd 125 196 192 7]

def writerAfter : Program := writerProgram.map (relocateInstruction 253 (.indexSub 170 170 194 3)) ++ [.halt]

def arrayProgram : Program := embedProgram arrayPrefix radiusProgram writerAfter (.indexLiteral 192 0 253)

def writerBefore : Program := arrayPrefix ++ radiusProgram.map (relocateInstruction 7 (.indexLiteral 192 0 253))

theorem prefix_length : arrayPrefix.length = 7 := by decide
theorem writerBefore_length : writerBefore.length = 253 := by decide
theorem arrayProgram_length : arrayProgram.length = 264 := by decide

theorem arrayProgram_as_writer : arrayProgram =
    embedProgram writerBefore writerProgram [.halt] (.indexSub 170 170 194 3) := by rfl

def readyState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 192 0
  let ix := Function.update ix 194 1
  {s with pc := 3,indices := Function.update ix 200 2}

theorem readyState_execute (s : MachineState) (hpc : s.pc = 0) :
    execute arrayProgram 3 s = some (readyState s) := by
  simp [execute,step,arrayProgram,embedProgram,arrayPrefix,hpc,readyState]

theorem guard_execute (s : MachineState) (hpc : s.pc = 3) :
    execute arrayProgram 1 s =
      some {s with pc := if s.indices 170 < s.indices 200 then 263 else 4} := by
  simp [execute,step,arrayProgram,embedProgram,arrayPrefix,hpc]

def resetState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 140 (s.indices 197)
  let ix := Function.update ix 141 (s.indices 195)
  {s with pc := 7,indices := Function.update ix 125 (s.indices 196)}

theorem resetState_execute (s : MachineState) (hpc : s.pc = 4) (hZero : s.indices 192 = 0) :
    execute arrayProgram 3 s = some (resetState s) := by
  simp [execute,step,arrayProgram,embedProgram,arrayPrefix,hpc,hZero,resetState]

def bridgeState (s : MachineState) : MachineState :=
  {s with pc := 253,indices := Function.update s.indices 192 0}

theorem bridgeState_execute (s : MachineState) (hpc : s.pc = 252) :
    execute arrayProgram 1 s = some (bridgeState s) := by
  have hRadiusHalt : radiusProgram[245]? = some .halt := by
    rw [radiusProgram_as_enclosure]
    simpa [enclosureBefore_length,relocateInstruction] using
      embedProgram_instruction enclosureBefore NLAScalarRadiusEnclosureMachine.enclosureProgram [] .halt .halt 187
        NLAScalarRadiusEnclosureMachine.enclosureProgram_halt
  have hStop : arrayProgram[252]? = some (.indexLiteral 192 0 253) := by
    simpa [arrayProgram,prefix_length,relocateInstruction] using
      embedProgram_instruction arrayPrefix radiusProgram writerAfter (.indexLiteral 192 0 253) .halt 245 hRadiusHalt
  simp [execute,step,hpc,hStop,bridgeState]

def poppedState (s : MachineState) : MachineState :=
  {s with pc := 3,indices := Function.update s.indices 170 (s.indices 170-1)}

theorem poppedState_execute (s : MachineState) (hpc : s.pc = 262) (hOne : s.indices 194 = 1) :
    execute arrayProgram 1 s = some (poppedState s) := by
  have hWriterHalt : writerProgram[9]? = some .halt := by rfl
  have hStop : arrayProgram[262]? = some (.indexSub 170 170 194 3) := by
    rw [arrayProgram_as_writer]
    simpa [writerBefore_length,relocateInstruction] using
      embedProgram_instruction writerBefore writerProgram [.halt] (.indexSub 170 170 194 3) .halt 9 hWriterHalt
  simp [execute,step,hpc,hStop,hOne,poppedState]

theorem arrayProgram_halt (s : MachineState) (hpc : s.pc = 263) : Halted arrayProgram s := by
  change arrayProgram[s.pc]? = some .halt
  rw [hpc,arrayProgram_as_writer]
  let before := writerBefore ++ writerProgram.map (relocateInstruction writerBefore.length (.indexSub 170 170 194 3))
  have hLength : before.length = 263 := by
    simp [before,writerBefore_length,writerProgram_length]
  change (before ++ [.halt])[263]? = some .halt
  rw [← hLength]
  exact instruction_at_prefix before [] .halt

/-- Restriction congruence allows the numeric factor-table scratch to be
    ignored without treating any ordinary output word as prefilled. -/
theorem pairWrite_congr_on (memory memory' : ℕ → ℝ) (P : ℕ → Prop)
    (hMemory : ∀ address, P address → memory address = memory' address)
    (leftBase rightBase position : ℕ) (l u : ℝ) :
    ∀ address, P address → pairWrite memory leftBase rightBase position l u address =
      pairWrite memory' leftBase rightBase position l u address := by
  intro address hP
  by_cases hR : address = rightBase+position
  · simp [pairWrite,hR]
  · simp only [pairWrite,Function.update_of_ne hR]
    by_cases hL : address = leftBase+position
    · simp only [hL,Function.update_self]
    · simp only [Function.update_of_ne hL]
      exact hMemory address hP

theorem fillPairs_congr_on (memory memory' : ℕ → ℝ) (P : ℕ → Prop)
    (hMemory : ∀ address, P address → memory address = memory' address)
    (leftBase rightBase start count : ℕ) (l u : ℝ) :
    ∀ address, P address → fillPairs memory leftBase rightBase start count l u address =
      fillPairs memory' leftBase rightBase start count l u address := by
  induction count generalizing memory memory' start with
  | zero => exact hMemory
  | succ count ih =>
    exact ih (pairWrite memory leftBase rightBase start l u) (pairWrite memory' leftBase rightBase start l u)
      (pairWrite_congr_on memory memory' P hMemory leftBase rightBase start l u) (start+1)

end NLAHullRadiusArrayControl
end
