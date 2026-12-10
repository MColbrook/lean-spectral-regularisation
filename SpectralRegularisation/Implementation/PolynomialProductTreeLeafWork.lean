module

/- Actual ordinary-memory leaves for a padded product tree. Runtime i<m
   writes X-z_i; padding writes1. Both complex input words are read before
   any write. No prepared coefficient table or tree is an input. -/
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

noncomputable section
namespace NLAPolynomialProductTreeLeaf
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial

def leafPolynomial (active : Bool) (z : ℂ) : Polynomial ℂ :=
  if active then X-C z else 1

def leafProgram : Program := [
  .indexLiteral 2 1 1,.literal 2 0 2,.literal 3 1 3,
  .indexBranchLT 0 1 4 17,
  .read 0 15 5,.indexAdd 3 15 2 6,.read 1 3 7,
  .sub 0 2 0 8,.sub 1 2 1 9,
  .write 16 0 10,.indexAdd 3 16 2 11,.write 3 1 12,
  .indexAdd 3 3 2 13,.write 3 3 14,.indexAdd 3 3 2 15,.write 3 2 16,
  .halt,
  .write 16 3 18,.indexAdd 3 16 2 19,.write 3 2 20,
  .indexAdd 3 3 2 21,.write 3 2 22,.indexAdd 3 3 2 23,.write 3 2 16]

def inputWord (s : MachineState) : ℂ :=
  ⟨s.memory (s.indices 15),s.memory (s.indices 15+1)⟩

def loaded (s : MachineState) : MachineState :=
  {s with
    pc := 7
    indices := Function.update (Function.update s.indices 2 1) 3 (s.indices 15+1)
    registers := Function.update (Function.update (Function.update (Function.update s.registers
      2 0) 3 1) 0 (inputWord s).re) 1 (inputWord s).im}

def leafMemory (s : MachineState) (active : Bool) : ℕ → ℝ :=
  let base := s.indices 16
  let z := inputWord s
  Function.update (Function.update (Function.update (Function.update s.memory
    base (if active then -z.re else 1)) (base+1) (if active then -z.im else 0))
    (base+2) (if active then 1 else 0)) (base+3) 0

def leafResult (s : MachineState) (active : Bool) : MachineState :=
  let r := Function.update (Function.update s.registers 2 0) 3 1
  let r := if active then
    Function.update (Function.update (Function.update (Function.update r
      0 (inputWord s).re) 1 (inputWord s).im) 0 (-(inputWord s).re)) 1 (-(inputWord s).im)
    else r
  {s with
    pc := 16
    indices := Function.update (Function.update s.indices 2 1) 3 (s.indices 16+3)
    registers := r
    memory := leafMemory s active}

theorem leafProgram_length : leafProgram.length = 24 := rfl

theorem load_execute (s : MachineState) (hpc : s.pc = 0) (hActive : s.indices 0 < s.indices 1) :
    execute leafProgram 7 s = some (loaded s) := by
  simp [execute,step,leafProgram,loaded,inputWord,hpc,hActive]

theorem store_execute (s : MachineState) :
    execute leafProgram 9 (loaded s) = some (leafResult s true) := by
  simp [execute,step,leafProgram,loaded,leafResult,leafMemory,inputWord]

theorem inactive_execute (s : MachineState) (hpc : s.pc = 0) (hInactive : ¬ s.indices 0 < s.indices 1) :
    execute leafProgram 11 s = some (leafResult s false) := by
  simp [execute,step,leafProgram,leafResult,leafMemory,hpc,hInactive]

theorem leafResult_memory (s : MachineState) (active : Bool) :
    ∀ a, a < s.indices 16 ∨ s.indices 16+4 ≤ a → (leafResult s active).memory a = s.memory a := by
  intro a ha
  change leafMemory s active a = s.memory a
  simp [leafMemory,Function.update_of_ne (by omega : a ≠ s.indices 16),
    Function.update_of_ne (by omega : a ≠ s.indices 16+1),
    Function.update_of_ne (by omega : a ≠ s.indices 16+2),
    Function.update_of_ne (by omega : a ≠ s.indices 16+3)]

theorem leafResult_indices (s : MachineState) (active : Bool) :
    ∀ i, i ≠ 2 → i ≠ 3 → (leafResult s active).indices i = s.indices i := by
  intro i h2 h3
  simp [leafResult,Function.update_of_ne h2,Function.update_of_ne h3]

theorem leafResult_registers (s : MachineState) (active : Bool) :
    ∀ i, 4 ≤ i → (leafResult s active).registers i = s.registers i := by
  intro i hi
  cases active <;> simp [leafResult,Function.update_of_ne (by omega : i ≠ 0),
    Function.update_of_ne (by omega : i ≠ 1),Function.update_of_ne (by omega : i ≠ 2),
    Function.update_of_ne (by omega : i ≠ 3)]

theorem leafResult_coefficients (s : MachineState) (active : Bool) :
    ∀ i < 2, readComplex (leafResult s active).memory (s.indices 16) i =
      (leafPolynomial active (inputWord s)).coeff i := by
  intro i hi
  interval_cases i <;> cases active <;>
    simp [readComplex,leafResult,leafMemory,leafPolynomial,Polynomial.coeff_sub,Polynomial.coeff_X,
      Polynomial.coeff_C,Polynomial.coeff_one,Complex.ext_iff,inputWord]

theorem leafPolynomial_monic (active : Bool) (z : ℂ) : (leafPolynomial active z).Monic := by
  cases active
  · exact monic_one
  · exact monic_X_sub_C z

theorem leafPolynomial_degree (active : Bool) (z : ℂ) :
    (leafPolynomial active z).degree < (2 : WithBot ℕ) := by
  cases active <;> simp [leafPolynomial]

theorem leafProgram_correct (s : MachineState) (hpc : s.pc = 0) :
    let active := decide (s.indices 0 < s.indices 1)
    ∃ steps final, execute leafProgram steps s = some final ∧ Halted leafProgram final ∧
      final.pc = 16 ∧ steps ≤ 16 ∧
      (∀ i < 2, readComplex final.memory (s.indices 16) i = (leafPolynomial active (inputWord s)).coeff i) ∧
      (∀ a, a < s.indices 16 ∨ s.indices 16+4 ≤ a → final.memory a = s.memory a) ∧
      (∀ i, i ≠ 2 → i ≠ 3 → final.indices i = s.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = s.registers i) := by
  dsimp only
  by_cases hActive : s.indices 0 < s.indices 1
  · refine ⟨16,leafResult s true,?_,?_,rfl,by decide,?_,leafResult_memory s true,
      leafResult_indices s true,leafResult_registers s true⟩
    · rw [show 16 = 7+9 by decide,execute_add,load_execute s hpc hActive,Option.bind_some]
      exact store_execute s
    · rfl
    · simpa only [decide_eq_true hActive] using leafResult_coefficients s true
  · refine ⟨11,leafResult s false,inactive_execute s hpc hActive,?_,rfl,by decide,?_,
      leafResult_memory s false,leafResult_indices s false,leafResult_registers s false⟩
    · rfl
    · simpa only [decide_eq_false hActive] using leafResult_coefficients s false

theorem leafProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc = before.length) :
    let active := decide (s.indices 0 < s.indices 1)
    ∃ steps final, execute (embedProgram before leafProgram after stop) steps s = some final ∧
      (embedProgram before leafProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+16 ∧ steps ≤ 16 ∧
      (∀ i < 2, readComplex final.memory (s.indices 16) i = (leafPolynomial active (inputWord s)).coeff i) ∧
      (∀ a, a < s.indices 16 ∨ s.indices 16+4 ≤ a → final.memory a = s.memory a) ∧
      (∀ i, i ≠ 2 → i ≠ 3 → final.indices i = s.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = s.registers i) := by
  dsimp only
  let source : MachineState := {s with pc := 0}
  obtain ⟨t,result,he,hh,hp,ht,hw,hm,hi,hr⟩ := leafProgram_correct source rfl
  have hStart : relocateState before.length source = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before leafProgram after stop t source result he
  rw [hStart] at hTrace
  exact ⟨t,relocateState before.length result,hTrace,
    embedProgram_halt_target before leafProgram after stop result hh,
    by change before.length+result.pc = _;rw [hp],ht,hw,hm,hi,hr⟩

end NLAPolynomialProductTreeLeaf
