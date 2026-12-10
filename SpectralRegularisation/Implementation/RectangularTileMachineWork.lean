module

public import SpectralRegularisation.Implementation.MatrixMemoryRefinementWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

noncomputable section
namespace NLARectangularTileMachine
open DeterministicSpectralRegularisation

/-! One ordinary-word tile copier serves padded gathers and clipped scatters.
Runtime0 is the square tile side. Bases15/16, source rows/columns20/21 and
origin22/23, destination rows/columns24/25 and origin26/27 are ordinary Nat
registers. Only the loop indices1..10 and real registers0/1 are scratch. -/

def tileProgram : Program := [
  .indexLiteral 1 0 1,.indexLiteral 3 1 2,.indexLiteral 4 2 3,
  .indexBranchLT 1 0 4 32,.indexLiteral 2 0 5,.indexBranchLT 2 0 6 31,
  .indexAdd 7 26 1 7,.indexAdd 8 27 2 8,
  .indexBranchLT 7 24 9 30,.indexBranchLT 8 25 10 30,
  .indexMul 10 7 25 11,.indexAdd 10 10 8 12,.indexMul 10 10 4 13,.indexAdd 10 16 10 14,
  .indexAdd 5 22 1 15,.indexAdd 6 23 2 16,
  .indexBranchLT 5 20 17 25,.indexBranchLT 6 21 18 25,
  .indexMul 9 5 21 19,.indexAdd 9 9 6 20,.indexMul 9 9 4 21,.indexAdd 9 15 9 22,
  .read 0 9 23,.indexAdd 9 9 3 24,.read 1 9 27,
  .literal 0 0 26,.literal 1 0 27,
  .write 10 0 28,.indexAdd 10 10 3 29,.write 10 1 30,
  .indexAdd 2 2 3 5,.indexAdd 1 1 3 3,.halt]

def ready (s : MachineState) : MachineState :=
  {s with pc := 3,indices := Function.update (Function.update (Function.update s.indices 1 0) 3 1) 4 2}

def destinationValid (s : MachineState) : Prop :=
  s.indices 26+s.indices 1 < s.indices 24 ∧ s.indices 27+s.indices 2 < s.indices 25

def sourceValid (s : MachineState) : Prop :=
  s.indices 22+s.indices 1 < s.indices 20 ∧ s.indices 23+s.indices 2 < s.indices 21

instance destinationValidDecidable (s : MachineState) : Decidable (destinationValid s) :=
  inferInstanceAs (Decidable (s.indices 26+s.indices 1 < s.indices 24 ∧ s.indices 27+s.indices 2 < s.indices 25))

instance sourceValidDecidable (s : MachineState) : Decidable (sourceValid s) :=
  inferInstanceAs (Decidable (s.indices 22+s.indices 1 < s.indices 20 ∧ s.indices 23+s.indices 2 < s.indices 21))

def destinationAddress (s : MachineState) : ℕ :=
  s.indices 16+2*((s.indices 26+s.indices 1)*s.indices 25+(s.indices 27+s.indices 2))

def sourceAddress (s : MachineState) : ℕ :=
  s.indices 15+2*((s.indices 22+s.indices 1)*s.indices 21+(s.indices 23+s.indices 2))

def inputCell (s : MachineState) : ℂ :=
  if sourceValid s then ⟨s.memory (sourceAddress s),s.memory (sourceAddress s+1)⟩ else 0

def geometry (s : MachineState) : MachineState :=
  {s with pc := 8,indices := Function.update (Function.update s.indices 7
    (s.indices 26+s.indices 1)) 8 (s.indices 27+s.indices 2)}

def addressed (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 10 (s.indices 7*s.indices 25+s.indices 8)
  let ix := Function.update ix 10 ((s.indices 7*s.indices 25+s.indices 8)*s.indices 4)
  let ix := Function.update ix 10 (s.indices 16+(s.indices 7*s.indices 25+s.indices 8)*s.indices 4)
  let ix := Function.update ix 5 (s.indices 22+s.indices 1)
  {s with pc := 16,indices := Function.update ix 6 (s.indices 23+s.indices 2)}

def loaded (s : MachineState) : MachineState :=
  let address := s.indices 15+(s.indices 5*s.indices 21+s.indices 6)*s.indices 4
  {s with
    pc := 27
    indices := Function.update s.indices 9 (address+s.indices 3)
    registers := Function.update (Function.update s.registers 0 (s.memory address))
      1 (s.memory (address+s.indices 3))}

def zeroed (s : MachineState) : MachineState :=
  {s with pc := 27,registers := Function.update (Function.update s.registers 0 0) 1 0}

def stored (s : MachineState) : MachineState :=
  {s with
    pc := 30
    indices := Function.update s.indices 10 (s.indices 10+s.indices 3)
    memory := Function.update (Function.update s.memory (s.indices 10) (s.registers 0))
      (s.indices 10+s.indices 3) (s.registers 1)}

def bodyResult (s : MachineState) : MachineState :=
  if destinationValid s then
    if sourceValid s then stored (loaded (addressed (geometry s)))
    else stored (zeroed (addressed (geometry s)))
  else {geometry s with pc := 30}

theorem tileProgram_length : tileProgram.length = 33 := rfl

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute tileProgram 3 s = some (ready s) := by
  simp [execute,step,tileProgram,hpc,ready]

theorem geometry_execute (s : MachineState) (hpc : s.pc = 6) :
    execute tileProgram 2 s = some (geometry s) := by
  simp [execute,step,tileProgram,hpc,geometry]

theorem addressed_execute (s : MachineState) (hpc : s.pc = 10) :
    execute tileProgram 6 s = some (addressed s) := by
  simp [execute,step,tileProgram,hpc,addressed]

theorem loaded_execute (s : MachineState) (hpc : s.pc = 18) :
    execute tileProgram 7 s = some (loaded s) := by
  simp [execute,step,tileProgram,hpc,loaded]

theorem zeroed_execute (s : MachineState) (hpc : s.pc = 25) :
    execute tileProgram 2 s = some (zeroed s) := by
  simp [execute,step,tileProgram,hpc,zeroed]

theorem stored_execute (s : MachineState) (hpc : s.pc = 27) :
    execute tileProgram 3 s = some (stored s) := by
  simp [execute,step,tileProgram,hpc,stored]

theorem source_stage_execute (s : MachineState) (hpc : s.pc = 16) :
    ∃ ticks, execute tileProgram ticks s = some
      (if s.indices 5 < s.indices 20 ∧ s.indices 6 < s.indices 21 then loaded s else zeroed s) ∧ ticks ≤ 9 := by
  by_cases hR : s.indices 5 < s.indices 20
  · by_cases hC : s.indices 6 < s.indices 21
    · have hGuard : execute tileProgram 2 s = some {s with pc := 18} := by
        simp [execute,step,tileProgram,hpc,hR,hC]
      refine ⟨9,?_,by decide⟩
      rw [show 9 = 2+7 by decide,execute_add,hGuard,Option.bind_some]
      simpa only [hR,hC,and_self,ite_true,loaded] using loaded_execute {s with pc := 18} rfl
    · have hGuard : execute tileProgram 2 s = some {s with pc := 25} := by
        simp [execute,step,tileProgram,hpc,hR,hC]
      refine ⟨4,?_,by decide⟩
      rw [show 4 = 2+2 by decide,execute_add,hGuard,Option.bind_some]
      simpa only [hC,and_false,ite_false,zeroed] using zeroed_execute {s with pc := 25} rfl
  · have hGuard : execute tileProgram 1 s = some {s with pc := 25} := by
      simp [execute,step,tileProgram,hpc,hR]
    refine ⟨3,?_,by decide⟩
    rw [show 3 = 1+2 by decide,execute_add,hGuard,Option.bind_some]
    simpa only [hR,false_and,ite_false,zeroed] using zeroed_execute {s with pc := 25} rfl

theorem body_execute (s : MachineState) (hpc : s.pc = 6)
    (_hOne : s.indices 3 = 1) (_hTwo : s.indices 4 = 2) :
    ∃ ticks, execute tileProgram ticks s = some (bodyResult s) ∧ ticks ≤ 22 := by
  have hGeometry := geometry_execute s hpc
  by_cases hDR : s.indices 26+s.indices 1 < s.indices 24
  · by_cases hDC : s.indices 27+s.indices 2 < s.indices 25
    · have hD : destinationValid s := ⟨hDR,hDC⟩
      have hGuard : execute tileProgram 2 (geometry s) = some {geometry s with pc := 10} := by
        simp [execute,step,tileProgram,geometry,hDR,hDC]
      have hAddress := addressed_execute {geometry s with pc := 10} rfl
      change execute tileProgram 6 {geometry s with pc := 10} = some (addressed (geometry s)) at hAddress
      obtain ⟨ticks,hSource,ht⟩ := source_stage_execute (addressed (geometry s)) rfl
      let chosen := if sourceValid s then loaded (addressed (geometry s)) else zeroed (addressed (geometry s))
      change execute tileProgram ticks (addressed (geometry s)) = some chosen at hSource
      have hChosenPC : chosen.pc = 27 := by dsimp only [chosen];split_ifs <;> rfl
      have hStored := stored_execute chosen hChosenPC
      have hFinal : stored chosen = bodyResult s := by
        simp only [bodyResult,ite_true,hD,chosen]
        split_ifs <;> rfl
      refine ⟨2+(2+(6+(ticks+3))),?_,by omega⟩
      rw [execute_add,hGeometry,Option.bind_some,execute_add,hGuard,Option.bind_some,
        execute_add,hAddress,Option.bind_some,execute_add,hSource,Option.bind_some,hStored,hFinal]
    · refine ⟨4,?_,by decide⟩
      rw [show 4 = 2+2 by decide,execute_add,hGeometry,Option.bind_some]
      simp [execute,step,tileProgram,bodyResult,destinationValid,geometry,hDR,hDC]
  · refine ⟨3,?_,by decide⟩
    rw [show 3 = 2+1 by decide,execute_add,hGeometry,Option.bind_some]
    simp [execute,step,tileProgram,bodyResult,destinationValid,geometry,hDR]

theorem body_pc (s : MachineState) : (bodyResult s).pc = 30 := by
  simp only [bodyResult]
  all_goals split_ifs <;> rfl

theorem body_memory (s : MachineState) (hOne : s.indices 3 = 1) (hTwo : s.indices 4 = 2) :
    (bodyResult s).memory = if destinationValid s then
      Function.update (Function.update s.memory (destinationAddress s) (inputCell s).re)
        (destinationAddress s+1) (inputCell s).im else s.memory := by
  by_cases hD : destinationValid s <;> by_cases hS : sourceValid s <;>
    simp [bodyResult,geometry,addressed,loaded,zeroed,stored,hD,hS,inputCell,
      sourceAddress,destinationAddress,hOne,hTwo,Nat.mul_comm]

theorem body_value (s : MachineState) (hOne : s.indices 3 = 1) (hTwo : s.indices 4 = 2)
    (hD : destinationValid s) :
    (⟨(bodyResult s).memory (destinationAddress s),
        (bodyResult s).memory (destinationAddress s+1)⟩ : ℂ) = inputCell s := by
  rw [body_memory s hOne hTwo,ite_eq_left hD]
  apply Complex.ext <;> simp

theorem body_memory_outside (s : MachineState) (hOne : s.indices 3 = 1) (hTwo : s.indices 4 = 2)
    (x : ℕ) (h : destinationValid s → x ≠ destinationAddress s ∧ x ≠ destinationAddress s+1) :
    (bodyResult s).memory x = s.memory x := by
  rw [body_memory s hOne hTwo]
  by_cases hD : destinationValid s
  · simp [hD,(h hD).1,(h hD).2]
  · simp [hD]

theorem body_indices (s : MachineState) (i : ℕ) (hLow : i < 5 ∨ 10 < i) :
    (bodyResult s).indices i = s.indices i := by
  have h5 : i ≠ 5 := by omega
  have h6 : i ≠ 6 := by omega
  have h7 : i ≠ 7 := by omega
  have h8 : i ≠ 8 := by omega
  have h9 : i ≠ 9 := by omega
  have h10 : i ≠ 10 := by omega
  unfold bodyResult
  split_ifs <;> simp [geometry,addressed,loaded,zeroed,stored,h5,h6,h7,h8,h9,h10]

theorem body_registers (s : MachineState) (i : ℕ) (hi : 2 ≤ i) :
    (bodyResult s).registers i = s.registers i := by
  unfold bodyResult
  split_ifs <;> simp [geometry,addressed,loaded,zeroed,stored,
    Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : i ≠ 1)]

end NLARectangularTileMachine
