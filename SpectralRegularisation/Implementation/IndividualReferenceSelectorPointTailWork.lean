module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorDefinitionsWork

@[expose] public section

/-! Actual guarded point writer. Address setup, scalar preparation, guarded
division and four writes are proved in separate bounded segments. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorPointTail
open DeterministicSpectralRegularisation NLAPolynomialDegree

def tailProgram : Program := [
  .indexMul 114133 114106 114132 1,
  .indexAdd 114139 114104 114133 2,.indexAdd 114140 114139 114131 3,
  .indexAdd 114141 114105 114133 4,.indexAdd 114142 114141 114131 5,
  .indexAdd 114143 114102 114133 6,.indexAdd 114144 114103 114133 7,
  .read 10 114143 8,.read 11 114144 9,.mul 12 10 11 10,.literal 13 0 11,
  .branchEQ 8 13 12 13,.literal 12 0 14,.div 12 12 8 14,
  .write 114139 8 15,.write 114140 13 16,
  .write 114141 12 17,.write 114142 13 18,.halt]

def gapAddress (s : MachineState) : ℕ := s.indices 114104+2*s.indices 114106
def scoreAddress (s : MachineState) : ℕ := s.indices 114105+2*s.indices 114106
def productValue (s : MachineState) : ℝ :=
  s.memory (s.indices 114102+2*s.indices 114106)*s.memory (s.indices 114103+2*s.indices 114106)
def scoreValue (s : MachineState) : ℝ := if s.registers 8=0 then 0 else productValue s/s.registers 8

def addressed (s : MachineState) : MachineState :=
  {s with
    pc:=7
    indices:=Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update s.indices
        114133 (2*s.indices 114106)) 114139 (gapAddress s)) 114140 (gapAddress s+1))
        114141 (scoreAddress s)) 114142 (scoreAddress s+1))
        114143 (s.indices 114102+2*s.indices 114106))
        114144 (s.indices 114103+2*s.indices 114106)}

def prepared (s : MachineState) : MachineState :=
  {addressed s with
    pc:=11
    registers:=Function.update (Function.update (Function.update (Function.update s.registers
      10 (s.memory (s.indices 114102+2*s.indices 114106)))
      11 (s.memory (s.indices 114103+2*s.indices 114106))) 12 (productValue s)) 13 0}

def divided (s : MachineState) : MachineState :=
  {prepared s with
    pc:=14
    registers:=Function.update (prepared s).registers 12 (scoreValue s)}

def written (s : MachineState) : MachineState :=
  {s with
    pc:=18
    memory:=Function.update (Function.update (Function.update (Function.update s.memory
      (s.indices 114139) (s.registers 8)) (s.indices 114140) (s.registers 13))
      (s.indices 114141) (s.registers 12)) (s.indices 114142) (s.registers 13)}

def finished (s : MachineState) : MachineState := written (divided s)

theorem program_length : tailProgram.length=19 := by decide

theorem address_execute (s : MachineState) (hp : s.pc=0)
    (hOne : s.indices 114131=1) (hTwo : s.indices 114132=2) :
    execute tailProgram 7 s=some (addressed s) := by
  simp [execute,step,tailProgram,hp,hOne,hTwo,addressed,gapAddress,scoreAddress,Nat.mul_comm]

theorem prepare_execute (s : MachineState) :
    execute tailProgram 4 (addressed s)=some (prepared s) := by
  simp [execute,step,tailProgram,prepared,addressed,productValue]

theorem branch_execute (s : MachineState) :
    execute tailProgram 2 (prepared s)=some (divided s) := by
  by_cases hg : s.registers 8=0
  · simp [execute,step,tailProgram,prepared,divided,scoreValue,hg]
  · simp [execute,step,tailProgram,prepared,divided,scoreValue,hg]

theorem write_execute (s : MachineState) (hp : s.pc=14) :
    execute tailProgram 4 s=some (written s) := by
  simp [execute,step,tailProgram,hp,written]

theorem program_correct (s : MachineState) (hp : s.pc=0)
    (hOne : s.indices 114131=1) (hTwo : s.indices 114132=2) :
    execute tailProgram 17 s=some (finished s) := by
  rw [show (17:ℕ)=7+(4+(2+4)) by decide,execute_add,address_execute s hp hOne hTwo,Option.bind_some]
  rw [execute_add,prepare_execute s,Option.bind_some,execute_add,branch_execute s,Option.bind_some]
  exact write_execute (divided s) rfl

theorem program_halted (s : MachineState) : Halted tailProgram (finished s) := by
  simp [Halted,tailProgram,finished,written]

theorem finished_memory (s : MachineState) (a : ℕ)
    (h0 : a≠gapAddress s) (h1 : a≠gapAddress s+1)
    (h2 : a≠scoreAddress s) (h3 : a≠scoreAddress s+1) :
    (finished s).memory a=s.memory a := by
  simp [finished,written,divided,prepared,addressed,h0,h1,h2,h3]

theorem finished_registers (s : MachineState) (i : ℕ) (hi : 14 ≤ i) :
    (finished s).registers i=s.registers i := by
  have h0 : i≠10 := by omega
  have h1 : i≠11 := by omega
  have h2 : i≠12 := by omega
  have h3 : i≠13 := by omega
  simp [finished,written,divided,prepared,h0,h1,h2,h3]

theorem finished_indices (s : MachineState) (i : ℕ)
    (h0 : i≠114133) (h1 : i≠114139) (h2 : i≠114140) (h3 : i≠114141)
    (h4 : i≠114142) (h5 : i≠114143) (h6 : i≠114144) :
    (finished s).indices i=s.indices i := by
  simp [finished,written,divided,prepared,addressed,h0,h1,h2,h3,h4,h5,h6]

theorem finished_paired_words (s : MachineState)
    (hSeparate : gapAddress s+2 ≤ scoreAddress s ∨ scoreAddress s+2 ≤ gapAddress s) :
    readComplex (finished s).memory (gapAddress s) 0=(s.registers 8:ℂ) ∧
      readComplex (finished s).memory (scoreAddress s) 0=(scoreValue s:ℂ) := by
  have h01 : gapAddress s≠scoreAddress s := by omega
  have h02 : gapAddress s≠scoreAddress s+1 := by omega
  have h12 : gapAddress s+1≠scoreAddress s := by omega
  have h13 : gapAddress s+1≠scoreAddress s+1 := by omega
  constructor <;> apply Complex.ext <;>
    simp [readComplex,finished,written,divided,prepared,addressed,h01,h02,h12,h13]

end NLAIndividualReferenceSelectorPointTail
end
