module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantProgramDraftWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! Actual trailing-entry update. All four source words are already read before the two
stores; no product/subtraction opcode is added. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation NLAPolynomialDegree

def productRegisters (s : MachineState) : ℕ→ℝ :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update s.registers 18 (s.registers 12*s.registers 16))
      20 (s.registers 13*s.registers 17))
      18 (s.registers 12*s.registers 16-s.registers 13*s.registers 17))
      19 (s.registers 12*s.registers 17))
      20 (s.registers 13*s.registers 16))
      19 (s.registers 12*s.registers 17+s.registers 13*s.registers 16)

def multipliedEntry (s : MachineState) : MachineState :=
  {s with pc:=119,registers:=productRegisters s}

def subtractedEntry (s : MachineState) : MachineState :=
  { s with
    pc := 121
    registers := Function.update (Function.update (productRegisters s)
      14 (s.registers 14-(s.registers 12*s.registers 16-s.registers 13*s.registers 17)))
      15 (s.registers 15-(s.registers 12*s.registers 17+s.registers 13*s.registers 16)) }

def storedEntry (s : MachineState) : MachineState :=
  { subtractedEntry s with
    pc := 123
    memory := Function.update (Function.update s.memory (s.indices 42630)
      ((subtractedEntry s).registers 14)) (s.indices 42631) ((subtractedEntry s).registers 15) }

theorem multipliedEntry_execute (s : MachineState) (hp : s.pc=113) :
    execute determinantProgram 6 s=some (multipliedEntry s) := by
  simp [execute,step,determinantProgram,hp,multipliedEntry,productRegisters]

theorem subtractedEntry_execute (s : MachineState) :
    execute determinantProgram 2 (multipliedEntry s)=some (subtractedEntry s) := by
  simp [execute,step,determinantProgram,multipliedEntry,productRegisters,subtractedEntry]

theorem storedEntry_execute (s : MachineState) (hp : s.pc=113) :
    execute determinantProgram 10 s=some (storedEntry s) := by
  have he : execute determinantProgram 2 (subtractedEntry s)=some (storedEntry s) := by
    simp [execute,step,determinantProgram,storedEntry,subtractedEntry]
  rw [show 10=6+(2+2) from rfl,execute_add,multipliedEntry_execute s hp,Option.bind_some,
    execute_add,subtractedEntry_execute s,Option.bind_some]
  exact he

theorem subtractedEntry_value (s : MachineState) :
    (⟨(subtractedEntry s).registers 14,(subtractedEntry s).registers 15⟩:ℂ)=
      (⟨s.registers 14,s.registers 15⟩:ℂ)-
        (⟨s.registers 12,s.registers 13⟩:ℂ)*(⟨s.registers 16,s.registers 17⟩:ℂ) := by
  apply Complex.ext <;> simp [subtractedEntry,productRegisters,Complex.mul_re,Complex.mul_im]

theorem storedEntry_value (s : MachineState) (hAdjacent : s.indices 42631=s.indices 42630+1) :
    readComplex (storedEntry s).memory (s.indices 42630) 0=
      (⟨s.registers 14,s.registers 15⟩:ℂ)-
        (⟨s.registers 12,s.registers 13⟩:ℂ)*(⟨s.registers 16,s.registers 17⟩:ℂ) := by
  rw [←subtractedEntry_value]
  apply Complex.ext <;> simp [readComplex,storedEntry,hAdjacent]

theorem storedEntry_memory_frame (s : MachineState) (address : ℕ)
    (hR : address ≠ s.indices 42630) (hI : address ≠ s.indices 42631) :
    (storedEntry s).memory address=s.memory address := by
  simp [storedEntry,hR,hI]

end NLAExactPivotDeterminantDraft
