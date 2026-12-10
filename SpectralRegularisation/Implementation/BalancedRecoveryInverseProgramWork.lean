module

public import SpectralRegularisation.Implementation.ComputedRecoveryDenominatorCallerWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicFastRootWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Fixed ordinary denominator -> charged gcd setup -> genuine gcd/Bezout
code. Correct inverse semantics follow separately under the prescribed
root-separation domain. The padding count is m and m+1, never 2^K. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryInverseProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def gcdAssignments : List Assignment := [
  .literal 32013 0,.literal 32014 1,
  .add 2000 32000 32014,.add 2001 32000 32013,
  .add 2002 32002 32013,.add 2003 32003 32013,.add 2004 17 32013]
def setupProgram : Program := program gcdAssignments
def denominatorReturn (radix : ℕ) : Instruction :=
  .copy 0 0 (NLAComputedRecoveryDenominatorProgram.computedProgram radix).length
def denominatorPrefix (radix : ℕ) : Program :=
  (NLAComputedRecoveryDenominatorProgram.computedProgram radix).map
    (relocateInstruction 0 (denominatorReturn radix))
def gcdReturn (radix : ℕ) : Instruction :=
  .copy 0 0 ((NLAComputedRecoveryDenominatorProgram.computedProgram radix).length+8)
def beforeGcd (radix : ℕ) : Program := denominatorPrefix radix++
  setupProgram.map (relocateInstruction
    (NLAComputedRecoveryDenominatorProgram.computedProgram radix).length (gcdReturn radix))
def inverseProgram (radix power : ℕ) : Program :=
  embedProgram (beforeGcd radix) (NLAPolynomialFullGcdMonicRoot.monicGcdProgram power) [] .halt
def afterDenominator (radix power : ℕ) : Program :=
  setupProgram.map (relocateInstruction
    (NLAComputedRecoveryDenominatorProgram.computedProgram radix).length (gcdReturn radix))++
  (NLAPolynomialFullGcdMonicRoot.monicGcdProgram power).map (relocateInstruction
    ((NLAComputedRecoveryDenominatorProgram.computedProgram radix).length+8) .halt)

theorem setupProgram_length : setupProgram.length=8 := by
  simp [setupProgram,program_length,gcdAssignments]

theorem denominatorPrefix_length (radix : ℕ) : (denominatorPrefix radix).length=
    (NLAComputedRecoveryDenominatorProgram.computedProgram radix).length := by
  simp [denominatorPrefix]

theorem beforeGcd_length (radix : ℕ) : (beforeGcd radix).length=
    (NLAComputedRecoveryDenominatorProgram.computedProgram radix).length+8 := by
  simp [beforeGcd,denominatorPrefix_length,setupProgram_length]

theorem as_denominator_embed (radix power : ℕ) : inverseProgram radix power=
    embedProgram [] (NLAComputedRecoveryDenominatorProgram.computedProgram radix)
      (afterDenominator radix power) (denominatorReturn radix) := by
  simp only [inverseProgram,embedProgram,List.append_nil,List.length_nil,List.nil_append]
  rw [beforeGcd_length]
  simp only [beforeGcd,afterDenominator,denominatorPrefix,List.append_assoc]

theorem as_setup_embed (radix power : ℕ) : inverseProgram radix power=
    embedProgram (denominatorPrefix radix) setupProgram
      ((NLAPolynomialFullGcdMonicRoot.monicGcdProgram power).map (relocateInstruction
        ((NLAComputedRecoveryDenominatorProgram.computedProgram radix).length+8) .halt))
      (gcdReturn radix) := by
  simp only [inverseProgram,embedProgram,List.append_nil]
  rw [beforeGcd_length,denominatorPrefix_length]
  simp only [beforeGcd,List.append_assoc]

theorem denominator_jump (radix power : ℕ) (s : MachineState)
    (hh : Halted (NLAComputedRecoveryDenominatorProgram.computedProgram radix) s) :
    execute (inverseProgram radix power) 1 (relocateState 0 s)=some
      {s with pc:=(NLAComputedRecoveryDenominatorProgram.computedProgram radix).length} := by
  have hf:=embedProgram_halt_target [] (NLAComputedRecoveryDenominatorProgram.computedProgram radix)
    (afterDenominator radix power) (denominatorReturn radix) s hh
  rw [←as_denominator_embed radix power] at hf
  simp only [List.length_nil,relocateState,Nat.zero_add] at hf
  simp [execute,step,hf,relocateState,denominatorReturn]

theorem setup_jump (radix power : ℕ) (s : MachineState) (hh : Halted setupProgram s) :
    execute (inverseProgram radix power) 1
      (relocateState (NLAComputedRecoveryDenominatorProgram.computedProgram radix).length s)=some
      {s with pc:=(NLAComputedRecoveryDenominatorProgram.computedProgram radix).length+8} := by
  have hf:=embedProgram_halt_target (denominatorPrefix radix) setupProgram
    ((NLAPolynomialFullGcdMonicRoot.monicGcdProgram power).map (relocateInstruction
      ((NLAComputedRecoveryDenominatorProgram.computedProgram radix).length+8) .halt))
    (gcdReturn radix) s hh
  rw [←as_setup_embed radix power,denominatorPrefix_length] at hf
  change (inverseProgram radix power)[(NLAComputedRecoveryDenominatorProgram.computedProgram radix).length+s.pc]?=
    some (gcdReturn radix) at hf
  simp [execute,step,hf,relocateState,gcdReturn]

theorem inverseProgram_length (radix power : ℕ) : (inverseProgram radix power).length=
    (NLAPolynomialFullGcdMonicRoot.monicGcdProgram power).length+
      (NLAComputedRecoveryDenominatorProgram.computedProgram radix).length+8 := by
  simp [inverseProgram,embedProgram,beforeGcd_length,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem gcd_setup_values (m source B arena : ℕ) (s : MachineState)
    (hM : s.indices 32000=m) (hSource : s.indices 32002=source)
    (hB : s.indices 32003=B) (hArena : s.indices 17=arena) :
    let t:=run gcdAssignments {s with pc:=0}
    t.indices 2000=m+1 ∧ t.indices 2001=m ∧ t.indices 2002=source ∧
      t.indices 2003=B ∧ t.indices 2004=arena ∧ t.indices 32013=0 ∧ t.indices 32014=1 ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ r,r∉[2000,2001,2002,2003,2004,32013,32014] → t.indices r=s.indices r) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [gcdAssignments,run,applyAssignment,destination,value,hM,hSource,hB,hArena]
  · simp [gcdAssignments,run,applyAssignment,destination,value,hM,hSource,hB,hArena]
  · simp [gcdAssignments,run,applyAssignment,destination,value,hM,hSource,hB,hArena]
  · simp [gcdAssignments,run,applyAssignment,destination,value,hM,hSource,hB,hArena]
  · simp [gcdAssignments,run,applyAssignment,destination,value,hM,hSource,hB,hArena]
  · simp [gcdAssignments,run,applyAssignment,destination,value,hM,hSource,hB,hArena]
  · simp [gcdAssignments,run,applyAssignment,destination,value,hM,hSource,hB,hArena]
  · intro r hr
    apply run_index_outside
    intro a ha
    simp [gcdAssignments] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [destination]

end NLABalancedRecoveryInverseProgram
end
