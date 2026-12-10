module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdAlgebraWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! Fixed ordinary eight-word writer and actual identity-transform base case.
Reuses the core's checked ordinary storeRowProgram; no matrix-write opcode. -/

noncomputable section
namespace NLAPolynomialTransformScalarWriter

open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAPolynomialHalfGcdAlgebra

def prefixCode : Program := [.indexLiteral 4 0 1,.indexLiteral 2 1 2,.indexAdd 3 1400 4 3]
def writerProgram : Program := embedProgram prefixCode storeRowProgram [] .halt

def ready (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 4 0
  let ix := Function.update ix 2 1
  {s with pc := 3,indices := Function.update ix 3 (s.indices 1400)}

def TransformWords (memory : ℕ → ℝ) (base count : ℕ) (T : Transform ℂ) : Prop :=
  (∀ i < count, readComplex memory base i = T.a.coeff i) ∧
  (∀ i < count, readComplex memory (base+2*count) i = T.b.coeff i) ∧
  (∀ i < count, readComplex memory (base+4*count) i = T.c.coeff i) ∧
  (∀ i < count, readComplex memory (base+6*count) i = T.d.coeff i)

theorem writerProgram_length : writerProgram.length = 20 := by
  simp [writerProgram,embedProgram,prefixCode,storeRowProgram_length]

theorem ready_execute (s : MachineState) (hpc : s.pc = 0) :
    execute writerProgram 3 s = some (ready s) := by
  simp [execute,DeterministicSpectralRegularisation.step,writerProgram,embedProgram,prefixCode,ready,hpc]

theorem writerProgram_correct (initial : MachineState) (hpc : initial.pc = 0) :
    ∃ final, execute writerProgram 19 initial = some final ∧ Halted writerProgram final ∧
      final.pc = 19 ∧ final.registers = initial.registers ∧
      (∀ i < 8, final.memory (initial.indices 1400+i) = initial.registers i) ∧
      (∀ x, x < initial.indices 1400 ∨ initial.indices 1400+8 ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, i ≠ 2 → i ≠ 3 → i ≠ 4 → final.indices i = initial.indices i) := by
  obtain ⟨v,hRun,hHalt,hReg,hPointer,hIx,hOut,hMem⟩ :=
    storeRowProgram_correct {(ready initial) with pc := 0} rfl (by simp [ready])
  have hStart : relocateState prefixCode.length {(ready initial) with pc := 0} = ready initial := by
    simp [prefixCode,relocateState,ready]
  have hEmbedded := embedProgram_execute prefixCode storeRowProgram [] .halt 16
    {(ready initial) with pc := 0} v hRun
  rw [hStart] at hEmbedded
  have hTrace := NLAScalarTrialSelector.execute_trans _ 3 16 initial _ _ (ready_execute initial hpc) hEmbedded
  have hPc : v.pc = 16 := by
    change storeRowProgram[v.pc]? = some .halt at hHalt
    have hLength : v.pc < storeRowProgram.length := List.getElem?_eq_some_iff.mp hHalt |>.1
    have hBound : v.pc ≤ 16 := by rw [storeRowProgram_length] at hLength;omega
    interval_cases v.pc <;> simp [storeRowProgram] at hHalt ⊢
  refine ⟨relocateState prefixCode.length v,hTrace,
    embedProgram_halt_target prefixCode storeRowProgram [] .halt v hHalt,?_,hReg,?_,hMem,?_⟩
  · simp [relocateState,prefixCode,hPc]
  · simpa [ready,relocateState] using hOut
  · intro i hi2 hi3 hi4
    simpa [ready,relocateState,Function.update_of_ne hi2,Function.update_of_ne hi3,Function.update_of_ne hi4] using hIx i hi3

theorem writerProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hpc : initial.pc = before.length) :
    ∃ final, execute (embedProgram before writerProgram after stop) 19 initial = some final ∧
      (embedProgram before writerProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+19 ∧ final.registers = initial.registers ∧
      (∀ i < 8, final.memory (initial.indices 1400+i) = initial.registers i) ∧
      (∀ x, x < initial.indices 1400 ∨ initial.indices 1400+8 ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, i ≠ 2 → i ≠ 3 → i ≠ 4 → final.indices i = initial.indices i) := by
  obtain ⟨final,hRun,hHalt,hPc,hReg,hOut,hMem,hIx⟩ := writerProgram_correct {initial with pc := 0} rfl
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before writerProgram after stop 19 {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length final,hAll,
    embedProgram_halt_target before writerProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hReg,hOut,hMem,hIx⟩

def identityPrefix : Program := [
  .literal 0 1 1,.literal 1 0 2,.literal 2 0 3,.literal 3 0 4,
  .literal 4 0 5,.literal 5 0 6,.literal 6 1 7,.literal 7 0 8]
def identityProgram : Program := embedProgram identityPrefix writerProgram [] .halt

def identityReady (s : MachineState) : MachineState :=
  let re := Function.update s.registers 0 1
  let re := Function.update re 1 0
  let re := Function.update re 2 0
  let re := Function.update re 3 0
  let re := Function.update re 4 0
  let re := Function.update re 5 0
  let re := Function.update re 6 1
  {s with pc := 8,registers := Function.update re 7 0}

theorem identityProgram_length : identityProgram.length = 28 := by
  simp [identityProgram,embedProgram,identityPrefix,writerProgram_length]

theorem identityReady_execute (s : MachineState) (hpc : s.pc = 0) :
    execute identityProgram 8 s = some (identityReady s) := by
  simp [execute,DeterministicSpectralRegularisation.step,identityProgram,embedProgram,identityPrefix,identityReady,hpc]

theorem identityProgram_correct (initial : MachineState) (hpc : initial.pc = 0) :
    ∃ final, execute identityProgram 27 initial = some final ∧ Halted identityProgram final ∧
      final.pc = 27 ∧ TransformWords final.memory (initial.indices 1400) 1 identity ∧
      (∀ x, x < initial.indices 1400 ∨ initial.indices 1400+8 ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, i ≠ 2 → i ≠ 3 → i ≠ 4 → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨final,hRun,hStop,hPc,hReg,hOut,hMem,hIx⟩ :=
    writerProgram_in_caller identityPrefix [] .halt (identityReady initial) (by simp [identityReady,identityPrefix])
  change execute identityProgram 19 (identityReady initial) = some final at hRun
  change Halted identityProgram final at hStop
  have hTrace := NLAScalarTrialSelector.execute_trans _ 8 19 initial _ final (identityReady_execute initial hpc) hRun
  have cells (j : ℕ) (hj : j < 8) : final.memory (initial.indices 1400+j) = (identityReady initial).registers j := hOut j hj
  refine ⟨final,hTrace,hStop,?_,?_,hMem,hIx,?_⟩
  · simpa [identityPrefix] using hPc
  · refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst i
      apply Complex.ext
      · simpa [readComplex,identity,identityReady] using cells 0 (by decide)
      · simpa [readComplex,identity,identityReady] using cells 1 (by decide)
    · intro i hi
      have hi0 : i = 0 := by omega
      subst i
      apply Complex.ext
      · simpa [readComplex,identity,identityReady] using cells 2 (by decide)
      · simpa [readComplex,identity,identityReady,Nat.add_assoc] using cells 3 (by decide)
    · intro i hi
      have hi0 : i = 0 := by omega
      subst i
      apply Complex.ext
      · simpa [readComplex,identity,identityReady] using cells 4 (by decide)
      · simpa [readComplex,identity,identityReady,Nat.add_assoc] using cells 5 (by decide)
    · intro i hi
      have hi0 : i = 0 := by omega
      subst i
      apply Complex.ext
      · simpa [readComplex,identity,identityReady] using cells 6 (by decide)
      · simpa [readComplex,identity,identityReady,Nat.add_assoc] using cells 7 (by decide)
  · intro i hi
    rw [congrFun hReg i]
    simp [identityReady,Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : i ≠ 1),
      Function.update_of_ne (by omega : i ≠ 2),Function.update_of_ne (by omega : i ≠ 3),
      Function.update_of_ne (by omega : i ≠ 4),Function.update_of_ne (by omega : i ≠ 5),
      Function.update_of_ne (by omega : i ≠ 6),Function.update_of_ne (by omega : i ≠ 7)]

theorem identityProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hpc : initial.pc = before.length) :
    ∃ final, execute (embedProgram before identityProgram after stop) 27 initial = some final ∧
      (embedProgram before identityProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+27 ∧ TransformWords final.memory (initial.indices 1400) 1 identity ∧
      (∀ x, x < initial.indices 1400 ∨ initial.indices 1400+8 ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, i ≠ 2 → i ≠ 3 → i ≠ 4 → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨final,hRun,hHalt,hPc,hWords,hMem,hIx,hReal⟩ := identityProgram_correct {initial with pc := 0} rfl
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before identityProgram after stop 27 {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length final,hAll,
    embedProgram_halt_target before identityProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hWords,hMem,hIx,hReal⟩

end NLAPolynomialTransformScalarWriter
end
