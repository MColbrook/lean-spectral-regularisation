module

public import SpectralRegularisation

@[expose] public section

/-! Ordinary interfaces for two uses of the attributed, already checked
NLAScalarIntegerPower.powerProgram. The natural exponent is calculated
from raw n0, then converted by indexToReal. G0 is the paper's exact
(delta/(8*n))^(n*(n-1))/16; the second power is 8^(n*(n-1)). -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleParameterCode
open DeterministicSpectralRegularisation

def setupProgram : Program := [
  .indexLiteral 106090 0 1,.indexAdd 106000 0 106090 2,
  .indexLiteral 106011 1 3,.indexSub 106012 106000 106011 4,
  .indexMul 106010 106000 106012 5,.indexToReal 0 106010 6,
  .indexToReal 106111 106000 7,.literal 106140 8 8,
  .mul 106141 106140 106111 9,.div 5 90000 106141 10,.halt]

def loaded (s : MachineState) : MachineState :=
  let n := s.indices 0
  {s with
    pc := 10
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 106090 0) 106000 n) 106011 1) 106012 (n-1))
      106010 (n*(n-1))
    registers := Function.update (Function.update (Function.update (Function.update
      (Function.update s.registers 0 (n*(n-1):ℕ)) 106111 (n:ℝ)) 106140 8)
      106141 (8*(n:ℝ))) 5 (s.registers 90000/(8*(n:ℝ)))}

def bridgeProgram : Program := [
  .copy 106121 4 1,.literal 106142 16 2,.div 106121 106121 106142 3,
  .indexToReal 0 106010 4,.literal 5 8 5,.halt]

def bridged (s : MachineState) : MachineState :=
  {s with
    pc := 5
    registers := Function.update (Function.update (Function.update (Function.update
      s.registers 106121 (s.registers 4/16)) 106142 16) 0 (s.indices 106010:ℝ)) 5 8}

def finishProgram : Program := [.copy 106122 4 1,.indexAdd 0 106000 106090 2,.halt]

def finished (s : MachineState) : MachineState :=
  {s with
    pc := 2
    registers := Function.update s.registers 106122 (s.registers 4)
    indices := Function.update s.indices 0 (s.indices 106000+s.indices 106090)}

theorem program_lengths : setupProgram.length=11 ∧ bridgeProgram.length=6 ∧ finishProgram.length=3 :=
  ⟨rfl,rfl,rfl⟩

theorem setup_correct (s : MachineState) (hp : s.pc=0) (hn : 1 ≤ s.indices 0) :
    execute setupProgram 10 s=some (loaded s) ∧ Halted setupProgram (loaded s) := by
  have hN : (0:ℝ) < (s.indices 0:ℝ) := by exact_mod_cast (show 0 < s.indices 0 by omega)
  have hDen : 8*(s.indices 0:ℝ)≠0 := by positivity
  constructor
  · simp [execute,step,setupProgram,loaded,hp,hDen]
  · rfl

theorem loaded_values (s : MachineState) :
    (loaded s).indices 106000=s.indices 0 ∧
      (loaded s).indices 106090=0 ∧
      (loaded s).indices 106010=s.indices 0*(s.indices 0-1) ∧
      (loaded s).registers 0=(s.indices 0*(s.indices 0-1):ℕ) ∧
      (loaded s).registers 5=s.registers 90000/(8*(s.indices 0:ℝ)) := by
  simp [loaded]

theorem loaded_frame (s : MachineState) :
    (loaded s).memory=s.memory ∧
      (∀ i,(i < 106000 ∨ 107000 ≤ i) → (loaded s).indices i=s.indices i) ∧
      ∀ i,6 ≤ i → i≠106111 → i≠106140 → i≠106141 →
        (loaded s).registers i=s.registers i := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    simp only [loaded,Function.update_of_ne (by omega : i≠106010),
      Function.update_of_ne (by omega : i≠106012),Function.update_of_ne (by omega : i≠106011),
      Function.update_of_ne (by omega : i≠106000),Function.update_of_ne (by omega : i≠106090)]
  · intro i hi h111 h140 h141
    simp only [loaded,Function.update_of_ne (by omega : i≠5),Function.update_of_ne h141,
      Function.update_of_ne h140,Function.update_of_ne h111,Function.update_of_ne (by omega : i≠0)]

theorem bridge_correct (s : MachineState) (hp : s.pc=0) :
    execute bridgeProgram 5 s=some (bridged s) ∧ Halted bridgeProgram (bridged s) := by
  constructor
  · simp [execute,step,bridgeProgram,bridged,hp]
    funext i
    by_cases hi : i=106121 <;> simp [Function.update_apply,hi]
  · rfl

theorem bridged_values (s : MachineState) :
    (bridged s).registers 106121=s.registers 4/16 ∧
      (bridged s).registers 0=(s.indices 106010:ℝ) ∧ (bridged s).registers 5=8 := by
  simp [bridged]

theorem bridged_frame (s : MachineState) :
    (bridged s).memory=s.memory ∧ (bridged s).indices=s.indices ∧
      ∀ i,6 ≤ i → i≠106121 → i≠106142 → (bridged s).registers i=s.registers i := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi h121 h142
  simp only [bridged,Function.update_of_ne (by omega : i≠5),Function.update_of_ne (by omega : i≠0),
    Function.update_of_ne h142,Function.update_of_ne h121]

theorem finish_correct (s : MachineState) (hp : s.pc=0) :
    execute finishProgram 2 s=some (finished s) ∧ Halted finishProgram (finished s) := by
  constructor
  · simp [execute,step,finishProgram,finished,hp]
  · rfl

theorem finished_values (s : MachineState) :
    (finished s).registers 106122=s.registers 4 ∧
      (finished s).indices 0=s.indices 106000+s.indices 106090 := by simp [finished]

theorem finished_frame (s : MachineState) :
    (finished s).memory=s.memory ∧
      (∀ i,i≠0 → (finished s).indices i=s.indices i) ∧
      ∀ i,i≠106122 → (finished s).registers i=s.registers i := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    simp only [finished,Function.update_of_ne hi]
  · intro i hi
    simp only [finished,Function.update_of_ne hi]

end NLARootOldPoleParameterCode
end
