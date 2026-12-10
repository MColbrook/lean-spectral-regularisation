module

/- Ordinary charged bridge from a compiled coefficient transform to the
   actual dense hull scanner. Structural fetch proof reused from the
   independently reviewed GraeffeProgramControlWork controller pattern. -/
public import SpectralRegularisation.Implementation.PolynomialZeroHullProgramWork
public import SpectralRegularisation.Implementation.GraeffeProgramControlWork

@[expose] public section

noncomputable section
namespace NLAGraeffeHullControl
open DeterministicSpectralRegularisation NLAHullCoefficientScanControl
open NLAGraeffeProgramControl (getElem_middle)

def bridgeCode (code : Program) (multiplier : ℕ) : Program := [
  .indexLiteral 3501 multiplier (code.length+1),
  .indexMul 3502 3501 0 (code.length+2),
  .indexAdd 171 17 3502 (code.length+3),
  .indexAdd 174 15 3500 (code.length+4),
  .indexAdd 175 0 3500 (code.length+5)]

def beforeScan (code : Program) (multiplier : ℕ) : Program :=
  code.map (relocateInstruction 0 (.indexLiteral 3500 0 code.length))++bridgeCode code multiplier

def hullProgram (code : Program) (multiplier : ℕ) : Program :=
  embedProgram (beforeScan code multiplier) scanProgram [] .halt

theorem bridgeCode_length (code : Program) (multiplier : ℕ) : (bridgeCode code multiplier).length = 5 := rfl

theorem beforeScan_length (code : Program) (multiplier : ℕ) :
    (beforeScan code multiplier).length = code.length+5 := by
  simp only [beforeScan,List.length_append,List.length_map,bridgeCode_length]

theorem hullProgram_length (code : Program) (multiplier : ℕ) :
    (hullProgram code multiplier).length = code.length+169 := by
  simp only [hullProgram,embedProgram,List.length_append,List.length_map,List.length_nil,
    beforeScan_length,scanProgram_length]

theorem program_as_transform (code : Program) (multiplier : ℕ) :
    hullProgram code multiplier = embedProgram [] code
      (bridgeCode code multiplier++scanProgram.map (relocateInstruction (code.length+5) .halt))
      (.indexLiteral 3500 0 code.length) := by
  simp only [hullProgram,embedProgram,beforeScan_length]
  simp only [beforeScan,List.length_nil,
    Nat.zero_add,List.nil_append,List.append_nil,List.append_assoc]

def bridgeState (code : Program) (multiplier : ℕ) (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 3500 0
  let ix := Function.update ix 3501 multiplier
  let ix := Function.update ix 3502 (multiplier*s.indices 0)
  let ix := Function.update ix 171 (s.indices 17+multiplier*s.indices 0)
  let ix := Function.update ix 174 (s.indices 15)
  {s with pc := code.length+5,indices := Function.update ix 175 (s.indices 0)}

theorem bridge_execute (code : Program) (multiplier : ℕ) (s : MachineState)
    (hFetch : (hullProgram code multiplier)[s.pc]? = some (.indexLiteral 3500 0 code.length)) :
    execute (hullProgram code multiplier) 6 s = some (bridgeState code multiplier s) := by
  have hFirst : execute (hullProgram code multiplier) 1 s = some
      {s with pc := code.length,indices := Function.update s.indices 3500 0} := by
    simp [execute,step,hFetch]
  let previous := code.map (relocateInstruction 0 (.indexLiteral 3500 0 code.length))
  have hPrevious : previous.length = code.length := by simp [previous]
  have hShape : hullProgram code multiplier = previous++bridgeCode code multiplier++
      scanProgram.map (relocateInstruction (code.length+5) .halt) := by
    simp only [hullProgram,embedProgram,beforeScan_length]
    simp only [beforeScan,previous,List.append_nil]
  have hGet : ∀ i : Fin 5, (hullProgram code multiplier)[code.length+i.val]? =
      (bridgeCode code multiplier)[i.val]? := by
    intro i
    rw [hShape,←hPrevious]
    exact getElem_middle _ _ _ i.val (by simpa only [bridgeCode_length] using i.isLt)
  have h0 := hGet ⟨0,by decide⟩;have h1 := hGet ⟨1,by decide⟩
  have h2 := hGet ⟨2,by decide⟩;have h3 := hGet ⟨3,by decide⟩;have h4 := hGet ⟨4,by decide⟩
  norm_num [bridgeCode] at h0 h1 h2 h3 h4
  rw [show 6 = 1+5 by decide,execute_add,hFirst,Option.bind_some]
  simp [execute,step,h0,h1,h2,h3,h4,bridgeState]

theorem bridge_arguments (code : Program) (multiplier P source arena : ℕ) (s : MachineState)
    (hP : s.indices 0 = P) (hSource : s.indices 15 = source) (hArena : s.indices 17 = arena) :
    (bridgeState code multiplier s).pc = code.length+5 ∧
    (bridgeState code multiplier s).indices 174 = source ∧
    (bridgeState code multiplier s).indices 171 = arena+multiplier*P ∧
    (bridgeState code multiplier s).indices 175 = P := by
  simp [bridgeState,hP,hSource,hArena]

theorem bridge_high_indices (code : Program) (multiplier : ℕ) (s : MachineState)
    (r : ℕ) (hr : 3503 ≤ r) : (bridgeState code multiplier s).indices r = s.indices r := by
  simp [bridgeState,Function.update_of_ne (by omega : r ≠ 175),
    Function.update_of_ne (by omega : r ≠ 174),Function.update_of_ne (by omega : r ≠ 171),
    Function.update_of_ne (by omega : r ≠ 3502),Function.update_of_ne (by omega : r ≠ 3501),
    Function.update_of_ne (by omega : r ≠ 3500)]

theorem bridge_memory_registers (code : Program) (multiplier : ℕ) (s : MachineState) :
    (bridgeState code multiplier s).memory = s.memory ∧
    (bridgeState code multiplier s).registers = s.registers := ⟨rfl,rfl⟩

end NLAGraeffeHullControl
end
