module

public import SpectralRegularisation.Implementation.LargeAnnulusOuterCallerWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Actual fixed code for degrees zero and one. No root extraction or array
preparation is an input operation: the linear root is read, negated and stored.
The zero-degree case writes no output words. Attribution: the checked
NaturalIndexCode compiler and ordinary complex-word model are reused. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBaseExecution
open Polynomial DeterministicSpectralRegularisation NLANaturalIndexCode
  NLAPolynomialDegree NLAComplexProjectionMemory

def assignments : List Assignment :=
  [.literal 3200 0,.literal 3201 1,.literal 3202 2,.add 18 0 3200,
    .add 19 17 3200,.mul 3203 0 3202,.add 20 17 3203]

def tailCode : Program := [
  .indexBranchLT 0 3201 17 8,
  .read 0 15 9,.indexAdd 3204 15 3201 10,.read 1 3204 11,
  .literal 2 0 12,.sub 0 2 0 13,.sub 1 2 1 14,
  .write 17 0 15,.indexAdd 3204 17 3201 16,.write 3204 1 17,.halt]

def baseProgram : Program := code assignments 0++tailCode

def ready (s : MachineState) : MachineState := run assignments s

def linearResult (s : MachineState) : MachineState :=
  {s with
    pc:=17,
    indices:=Function.update s.indices 3204 (s.indices 17+1),
    registers:=Function.update (Function.update (Function.update s.registers 2 0) 0 (-s.memory (s.indices 15))) 1 (-s.memory (s.indices 15+1)),
    memory:=storePair s.memory (s.indices 17) (s.indices 17+1) (-readComplex s.memory (s.indices 15) 0)}

def outputRoots (m : ℕ) (p : ℂ[X]) : List ℂ := if m=0 then [] else [-p.coeff 0]

theorem baseProgram_length : baseProgram.length=18 := by decide

theorem ready_values (s : MachineState) :
    (ready s).indices 0=s.indices 0 ∧ (ready s).indices 15=s.indices 15 ∧
      (ready s).indices 17=s.indices 17 ∧ (ready s).indices 18=s.indices 0 ∧
      (ready s).indices 19=s.indices 17 ∧
      (ready s).indices 20=s.indices 17+2*s.indices 0 ∧
      (ready s).indices 3201=1 ∧ (ready s).memory=s.memory ∧
      (ready s).registers=s.registers := by
  simp [ready,assignments,run,applyAssignment,value,destination,Nat.mul_comm]

theorem initial_prefix (s : MachineState) (hpc : s.pc=0) :
    execute baseProgram 7 s=some (ready s) ∧ (ready s).pc=7 := by
  have h:=code_execute assignments [] tailCode s hpc
  constructor
  · simpa only [baseProgram,ready,show assignments.length=7 from rfl,List.length_nil,List.nil_append] using h
  · simpa [ready,assignments,hpc] using run_pc assignments s

theorem zero_tail (s : MachineState) (hpc : s.pc=7)
    (hM : s.indices 0=0) (hOne : s.indices 3201=1) :
    execute baseProgram 1 s=some {s with pc:=17} := by
  simp [execute,step,baseProgram,code,assignments,tailCode,hpc,hM,hOne]

theorem linear_tail (s : MachineState) (hpc : s.pc=7)
    (hM : s.indices 0=1) (hOne : s.indices 3201=1) :
    execute baseProgram 10 s=some (linearResult s) := by
  simp [execute,step,baseProgram,code,assignments,tailCode,hpc,hM,hOne,
    linearResult,storePair,readComplex,Complex.neg_re,Complex.neg_im]
  funext i
  by_cases h0 : i=0
  · simp [h0]
  · by_cases h1 : i=1
    · simp [h1]
    · by_cases h2 : i=2 <;> simp [h0,h1,h2]

theorem monic_degree_zero (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=0) : p=1 := by
  ext i
  by_cases h : i=0
  · subst i
    simpa [Polynomial.leadingCoeff,hDegree] using hMonic.leadingCoeff
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [Polynomial.coeff_one,h]

theorem monic_degree_one (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=1) :
    p=X-C (-p.coeff 0) := by
  ext i
  by_cases h0 : i=0
  · subst i;simp
  · by_cases h1 : i=1
    · subst i
      simpa [Polynomial.leadingCoeff,hDegree] using hMonic.leadingCoeff
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [Polynomial.coeff_X,Polynomial.coeff_C,h0,h1,Ne.symm h1]

theorem outputRoots_factorization (m : ℕ) (hm : m ≤ 1) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m) :
    (outputRoots m p).length=m ∧ p=((outputRoots m p).map (fun z => X-C z)).prod := by
  have hCases : m=0 ∨ m=1 := by omega
  rcases hCases with h0|h1
  · constructor
    · simp [outputRoots,h0]
    · simpa [outputRoots,h0] using monic_degree_zero p hMonic (hDegree.trans h0)
  · constructor
    · simp [outputRoots,h1]
    · simpa [outputRoots,h1] using monic_degree_one p hMonic (hDegree.trans h1)

theorem program_halted (s : MachineState) (hpc : s.pc=17) : Halted baseProgram s := by
  simp [Halted,baseProgram,code,assignments,tailCode,hpc]

end NLARootBaseExecution
end
