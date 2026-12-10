module

public import SpectralRegularisation.Implementation.PolynomialEuclideanWeightWork

@[expose] public section

/-! Charged multiplication of an outer resultant prefix weight by the local
half-round/Euclidean factor. Every scalar is an ordinary real-register word. -/
noncomputable section
namespace NLAPolynomialFullGcdWeightProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAResultantScalarFactorMachine (word)

def inputAssignments : List Assignment := [
  .literal 13010 0,.literal 13011 1,.sub 1130 13000 13011,.sub 1131 13001 13011,.literal 1621 0,
  .add 13020 0 13010,.add 13021 1 13010,.add 13022 15 13010,
  .add 13023 16 13010,.add 13024 17 13010,.add 13025 18 13010,
  .add 13026 19 13010,.add 13027 20 13010,.add 13028 21 13010]

def outputAssignments : List Assignment := [
  .add 0 13020 13010,.add 1 13021 13010,.add 15 13022 13010,
  .add 16 13023 13010,.add 17 13024 13010,.add 18 13025 13010,
  .add 19 13026 13010,.add 20 13027 13010,.add 21 13028 13010]

def realSetupProgram : Program := [.copy 32 48 1,.copy 33 49 2,.copy 36 34 3,.copy 37 35 4,.halt]

def realSetupResult (s : MachineState) : MachineState :=
  {s with pc:=4,registers:=Function.update (Function.update (Function.update
    (Function.update s.registers 32 (s.registers 48)) 33 (s.registers 49))
      36 (s.registers 34)) 37 (s.registers 35)}

def globalProductProgram : Program := [
  .mul 60 64 32 1,.mul 61 65 33 2,.sub 62 60 61 3,
  .mul 60 64 33 4,.mul 61 65 32 5,.add 65 60 61 6,.copy 64 62 7,.halt]

def globalProductResult (s : MachineState) : MachineState :=
  let x:=s.registers 64*s.registers 32-s.registers 65*s.registers 33
  let y:=s.registers 64*s.registers 33+s.registers 65*s.registers 32
  {s with pc:=7,registers:=Function.update (Function.update (Function.update
    (Function.update (Function.update s.registers 60 (s.registers 64*s.registers 33))
      61 (s.registers 65*s.registers 32)) 62 x) 65 y) 64 x}

def weightProgram : Program := sequence (program inputAssignments)
  (sequence realSetupProgram (sequence NLAPolynomialEuclideanWeight.weightProgram
    (sequence globalProductProgram (program outputAssignments))))

theorem realSetupProgram_correct (s : MachineState) (hpc : s.pc=0) :
    execute realSetupProgram 4 s=some (realSetupResult s) ∧
      Halted realSetupProgram (realSetupResult s) := by
  constructor
  · simp [execute,step,realSetupProgram,realSetupResult,hpc]
  · rfl

theorem realSetup_values (s : MachineState) :
    word (realSetupResult s) 32 33=word s 48 49 ∧
      word (realSetupResult s) 36 37=word s 34 35 ∧
      word (realSetupResult s) 38 39=word s 38 39 := by
  simp [word,realSetupResult]

theorem realSetup_frame (s : MachineState) (i : ℕ) (hi : 38 ≤ i) :
    (realSetupResult s).registers i=s.registers i := by
  simp [realSetupResult,show i ≠ 32 by omega,show i ≠ 33 by omega,
    show i ≠ 36 by omega,show i ≠ 37 by omega]

theorem globalProductProgram_correct (s : MachineState) (hpc : s.pc=0) :
    execute globalProductProgram 7 s=some (globalProductResult s) ∧
      Halted globalProductProgram (globalProductResult s) := by
  constructor
  · simp [execute,step,globalProductProgram,globalProductResult,hpc]
    funext i
    by_cases h60 : i=60 <;> by_cases h61 : i=61 <;> by_cases h62 : i=62 <;>
      by_cases h64 : i=64 <;> by_cases h65 : i=65 <;> simp_all [Function.update_apply]
  · rfl

theorem globalProduct_value (s : MachineState) :
    word (globalProductResult s) 64 65=word s 64 65*word s 32 33 := by
  apply Complex.ext <;> simp [word,globalProductResult,Complex.mul_re,Complex.mul_im]

theorem globalProduct_frame (s : MachineState) (i : ℕ) (hi : 70 ≤ i) :
    (globalProductResult s).registers i=s.registers i := by
  simp [globalProductResult,show i ≠ 60 by omega,show i ≠ 61 by omega,
    show i ≠ 62 by omega,show i ≠ 64 by omega,show i ≠ 65 by omega]

theorem weightProgram_length : weightProgram.length=182 := by
  simp [weightProgram,NLAPolynomialFirstReturn.sequence_length,program_length,
    inputAssignments,outputAssignments,realSetupProgram,globalProductProgram,
    NLAPolynomialEuclideanWeight.weightProgram_length]

end NLAPolynomialFullGcdWeightProgram
end
