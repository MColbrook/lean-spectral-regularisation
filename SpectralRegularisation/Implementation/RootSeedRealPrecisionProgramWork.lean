module

public import SpectralRegularisation.Implementation.RootRealDyadicCountRootWork
public import SpectralRegularisation.Implementation.RootSeedRealPrecisionParametersWork

@[expose] public section

/-! The fixed precision setup uses only the original natural dimension and
REAL89=delta. It computes the real ratio64n/delta, then the ordinary count
loop, saves L and computes the precision polynomial by nine natural ops. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedRealPrecisionProgram
open DeterministicSpectralRegularisation
open NLARootRealDyadicCount NLARootSeedRealPrecisionParameters

def setupPrefix : Program := [
  .indexLiteral 91090 0 1,.indexAdd 91000 0 91090 2,
  .copy 90000 89 3,.indexToReal 0 0 4,.literal 3 64 5,
  .mul 0 0 3 6,.div 0 0 89 7]

def countAfter : Program :=
  [.indexAdd 91010 0 91090 16] ++
    parameterProgram.map (relocateInstruction 16 .halt)

def precisionProgram : Program :=
  embedProgram setupPrefix countProgram countAfter (.copy 0 0 15)

def beforeParameters : Program :=
  setupPrefix ++ countProgram.map (relocateInstruction 7 (.copy 0 0 15)) ++
    [.indexAdd 91010 0 91090 16]

def countReady (s : MachineState) : MachineState :=
  {s with
    pc := 7
    indices := Function.update (Function.update s.indices 91090 0) 91000 (s.indices 0)
    registers := fun i => if i=0 then (s.indices 0:ℝ)*64/s.registers 89
      else if i=3 then 64 else if i=90000 then s.registers 89 else s.registers i}

def countSaved (s : MachineState) : MachineState :=
  {s with
    pc := 16
    indices := Function.update s.indices 91010 (s.indices 0+s.indices 91090)}

theorem precisionProgram_length : precisionProgram.length=26 := rfl

theorem beforeParameters_length : beforeParameters.length=16 := rfl

theorem precisionProgram_as_parameters :
    precisionProgram=embedProgram beforeParameters parameterProgram [] .halt := rfl

theorem ratio_setup (s : MachineState) (hp : s.pc=0) (hd : s.registers 89 ≠ 0) :
    execute precisionProgram 7 s=some (countReady s) := by
  simp [execute,step,precisionProgram,embedProgram,setupPrefix,hp,countReady,hd,Function.update_apply]
  funext i
  by_cases h0 : i=0
  · simp [h0]
  by_cases h3 : i=3
  · simp [h3]
  by_cases hd : i=90000
  · simp [hd]
  · simp [h0,h3,hd]

theorem count_return (s : MachineState) (hp : s.pc=14) :
    execute precisionProgram 1 s=some {s with pc:=15} := by
  simp [execute,step,precisionProgram,embedProgram,setupPrefix,
    countProgram,hp,countAfter,relocateInstruction]

theorem count_save (s : MachineState) (hp : s.pc=15) :
    execute precisionProgram 1 s=some (countSaved s) := by
  simp [execute,step,precisionProgram,embedProgram,setupPrefix,
    countProgram,hp,countAfter,countSaved]

theorem countReady_values (s : MachineState) :
    (countReady s).indices 0=s.indices 0 ∧
      (countReady s).indices 91000=s.indices 0 ∧ (countReady s).indices 91090=0 ∧
      (countReady s).registers 0=(s.indices 0:ℝ)*64/s.registers 89 ∧
      (countReady s).registers 89=s.registers 89 ∧
      (countReady s).registers 90000=s.registers 89 := by
  simp [countReady]

theorem countReady_frames (s : MachineState) :
    (countReady s).memory=s.memory ∧
      (∀i, i ≠ 91090 → i ≠ 91000 → (countReady s).indices i=s.indices i) ∧
      (∀i,4 ≤ i → i ≠ 90000 → (countReady s).registers i=s.registers i) := by
  refine ⟨rfl,?_,?_⟩
  · intro i h0 h1
    simp [countReady,h0,h1]
  · intro i hi hd
    simp [countReady,hd,show i ≠ 0 by omega,show i ≠ 3 by omega]

end NLARootSeedRealPrecisionProgram
end
