module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPowerLoopWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorGreedyMathWork

@[expose] public section

/-! Literal descending squaring-table kernel. It uses only natural
doubling/addition/subtraction and actual REAL table reads/comparisons. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorGreedyCode
open DeterministicSpectralRegularisation

def greedyProgram : Program := [
  .indexLiteral 114212 0 1,.indexLiteral 114210 1 2,.indexLiteral 114211 2 3,
  .indexLiteral 114202 0 4,.indexAdd 114201 114181 114212 5,.literal 19 1 6,
  .indexMul 114207 114200 114211 7,.indexAdd 114207 114011 114207 8,
  .read 18 114207 9,.mul 18 16 18 10,.branchLT 17 18 11 21,
  .indexBranchLT 114212 114201 12 21,.indexSub 114201 114201 114210 13,
  .indexAdd 114204 114180 114201 14,.read 20 114204 15,.mul 22 19 20 16,
  .indexMul 114202 114202 114211 17,.branchLT 18 22 20 18,
  .copy 19 22 19,.indexAdd 114202 114202 114210 20,.copy 0 0 11,
  .indexAdd 114208 114012 114200 22,.indexToReal 23 114202 23,.write 114208 23 24,.halt]

def ratioValue (initial : MachineState) : ℝ :=
  initial.registers 16*initial.memory (initial.indices 114011+2*initial.indices 114200)

def prepared (s : MachineState) : MachineState :=
  {s with
    pc:=10
    indices:=Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.indices 114212 0) 114210 1) 114211 2)
      114202 0) 114201 (s.indices 114181)) 114207 (s.indices 114011+2*s.indices 114200)
    registers:=Function.update (Function.update s.registers 19 1) 18 (ratioValue s)}

def trialValue (s : MachineState) : ℝ := s.memory (s.indices 114180+(s.indices 114201-1))

def candidateValue (s : MachineState) : ℝ := s.registers 19*trialValue s

def nextGamma (s : MachineState) : ℕ :=
  2*s.indices 114202+(if candidateValue s ≤ s.registers 18 then 1 else 0)

def nextPower (s : MachineState) : ℝ :=
  if candidateValue s ≤ s.registers 18 then candidateValue s else s.registers 19

def descended (s : MachineState) : MachineState :=
  {s with
    pc:=11
    indices:=Function.update (Function.update (Function.update s.indices
      114201 (s.indices 114201-1)) 114204 (s.indices 114180+(s.indices 114201-1)))
      114202 (nextGamma s)
    registers:=Function.update (Function.update (Function.update s.registers
      20 (trialValue s)) 22 (candidateValue s)) 19 (nextPower s)}

def weightAddress (s : MachineState) : ℕ := s.indices 114012+s.indices 114200

def published (s : MachineState) : MachineState :=
  {s with
    pc:=24
    indices:=Function.update s.indices 114208 (weightAddress s)
    registers:=Function.update s.registers 23 (s.indices 114202:ℝ)
    memory:=Function.update s.memory (weightAddress s) (s.indices 114202:ℝ)}

def ProtectedIndex (i : ℕ) : Prop :=
  i≠114201 ∧ i≠114202 ∧ i≠114204 ∧ i≠114207 ∧ i≠114208 ∧
    i≠114210 ∧ i≠114211 ∧ i≠114212

def ProtectedReal (i : ℕ) : Prop := i≠18 ∧ i≠19 ∧ i≠20 ∧ i≠22 ∧ i≠23

structure Cache (initial : MachineState) (j g : ℕ) (p : ℝ) (s : MachineState) : Prop where
  level : s.indices 114201=j
  gamma : s.indices 114202=g
  power : s.registers 19=p
  ratio : s.registers 18=ratioValue initial
  one : s.indices 114210=1
  two : s.indices 114211=2
  zero : s.indices 114212=0
  memory : s.memory=initial.memory
  metadata : ∀ i,ProtectedIndex i → s.indices i=initial.indices i
  reals : ∀ i,ProtectedReal i → s.registers i=initial.registers i

theorem program_length : greedyProgram.length=25 := by decide

theorem prepared_execute (s : MachineState) (hp : s.pc=0) :
    execute greedyProgram 10 s=some (prepared s) := by
  simp [execute,step,greedyProgram,hp,prepared,ratioValue,Nat.mul_comm]

theorem publish_execute (s : MachineState) (hp : s.pc=21) :
    execute greedyProgram 3 s=some (published s) := by
  simp [execute,step,greedyProgram,hp,published,weightAddress]

theorem published_halted (s : MachineState) : Halted greedyProgram (published s) := by
  simp [Halted,greedyProgram,published]

theorem cache_pc_transfer {initial s : MachineState} {j g : ℕ} {p : ℝ}
    (h : Cache initial j g p s) (pc : ℕ) : Cache initial j g p {s with pc:=pc} := by exact {h with}

end NLAIndividualReferenceSelectorGreedyCode
end
