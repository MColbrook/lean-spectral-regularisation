module

public import SpectralRegularisation.Implementation.PolynomialPadCopyWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdLiftWork

@[expose] public section

/-! Actual ordinary-array high-part extraction for balanced half-GCD calls.
The numerical cut is an input; its parent must compute the prescribed half-cut.
No high-part coefficient table or execution trace is supplied. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLAPolynomialHighPartMachine

open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAPolynomialHalfGcdLift

def prefixCode : Program := [
  .indexLiteral 2 0 1,.indexLiteral 3 2 2,.indexSub 0 1280 1283 3,
  .indexAdd 1284 0 2 4,.indexMul 16 1283 3 5,.indexAdd 16 16 1281 6,
  .indexAdd 17 1282 2 7,.indexLiteral 20 1 8]

def highPartProgram : Program := embedProgram prefixCode NLAToomStridedGather.gatherProgram [] .halt

def ready (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 3 2
  let ix := Function.update ix 0 (s.indices 1280-s.indices 1283)
  let ix := Function.update ix 1284 (s.indices 1280-s.indices 1283)
  let ix := Function.update ix 16 (s.indices 1283*2)
  let ix := Function.update ix 16 (s.indices 1283*2+s.indices 1281)
  let ix := Function.update ix 17 (s.indices 1282)
  {s with pc := 8,indices := Function.update ix 20 1}

theorem prefixCode_length : prefixCode.length = 8 := rfl

theorem highPartProgram_length : highPartProgram.length = 27 := by decide

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute highPartProgram 8 s = some (ready s) := by
  simp [execute,step,highPartProgram,embedProgram,prefixCode,hpc,ready]

theorem highPart_coeff (k i : ℕ) (p : Polynomial ℂ) : (highPart k p).coeff i = p.coeff (i+k) := by
  have h := congrArg (fun q : Polynomial ℂ => q.coeff (i+k)) (split_low_high k p)
  simpa [coeff_add,NLANewtonReciprocal.truncate_coeff_above k p (i+k) (by omega)] using h.symm

theorem highPart_degree_lt (N k : ℕ) (p : Polynomial ℂ) (hp : p.degree < (N : WithBot ℕ)) :
    (highPart k p).degree < ((N-k : ℕ) : WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rw [highPart_coeff]
  exact (degree_lt_iff_coeff_zero _ _).mp hp (i+k) (by omega)

theorem highPartProgram_correct (N k source destination : ℕ) (p : Polynomial ℂ)
    (hp : p.degree < (N : WithBot ℕ)) (hSeparate : source+2*N ≤ destination)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 1280 = N) (hK : initial.indices 1283 = k)
    (hS : initial.indices 1281 = source) (hD : initial.indices 1282 = destination)
    (hWords : ∀ i < N, readComplex initial.memory source i = p.coeff i) :
    ∃ ticks final, execute highPartProgram ticks initial = some final ∧ Halted highPartProgram final ∧
      final.pc = 26 ∧ final.indices 1284 = N-k ∧ final.indices 0 = N-k ∧
      (highPart k p).degree < ((N-k : ℕ) : WithBot ℕ) ∧
      (∀ i < N-k, readComplex final.memory destination i = (highPart k p).coeff i) ∧
      (∀ i < N, readComplex final.memory source i = p.coeff i) ∧
      (∀ x, x < destination ∨ destination+2*(N-k) ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 7 ≤ i → i ≠ 16 → i ≠ 17 → i ≠ 20 → i ≠ 1284 → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 11*(N-k)+16 := by
  have hSep : destination+2*(N-k) ≤ source+2*k ∨ source+2*k+2*1*(N-k) ≤ destination := by
    by_cases h : k ≤ N
    · right;omega
    · simpa [Nat.sub_eq_zero_of_le (by omega : N ≤ k)] using le_total destination (source+2*k)
  obtain ⟨ticks,final,hRun,hStop,hPc,hOut,hMem,hCount,hIx,hReal,hCost⟩ :=
    NLAToomStridedGather.gatherProgram_in_caller prefixCode [] .halt
      (N-k) (source+2*k) destination 1 (ready initial)
      (by simp [ready,prefixCode_length]) (by simp [ready,hN,hK])
      (by simp [ready,hK,hS,Nat.mul_comm,Nat.add_comm]) (by simp [ready,hD])
      (by simp [ready]) (by decide) hSep
  change execute highPartProgram ticks (ready initial) = some final at hRun
  change Halted highPartProgram final at hStop
  have hAll := NLAScalarTrialSelector.execute_trans _ 8 ticks initial _ final (setup_execute initial hpc) hRun
  have frame : ∀ x, x < destination ∨ destination+2*(N-k) ≤ x → final.memory x = initial.memory x := hMem
  refine ⟨8+ticks,final,hAll,hStop,?_,?_,hCount,highPart_degree_lt N k p hp,?_,?_,frame,?_,hReal,by omega⟩
  · simpa [prefixCode_length] using hPc
  · simpa [ready,hN,hK] using hIx 1284 (by decide)
  · intro i hi
    have hCopy := hOut i hi
    change readComplex final.memory destination i = readComplex initial.memory (source+2*k) (1*i) at hCopy
    rw [one_mul] at hCopy
    have hAddress : readComplex initial.memory (source+2*k) i = readComplex initial.memory source (i+k) := by
      have hr : source+2*k+2*i = source+2*(i+k) := by omega
      simp only [readComplex,hr]
    exact hCopy.trans (hAddress.trans ((hWords (i+k) (by omega)).trans (highPart_coeff k i p).symm))
  · intro i hi
    have hr := frame (source+2*i) (Or.inl (by omega))
    have him := frame (source+2*i+1) (Or.inl (by omega))
    exact (NLAPolynomialPadCopy.readComplex_congr source i hr him).trans (hWords i hi)
  · intro i hi hi16 hi17 hi20 hi1284
    simpa [ready,Function.update_of_ne hi16,Function.update_of_ne hi17,Function.update_of_ne hi20,
      Function.update_of_ne hi1284,Function.update_of_ne (by omega : i ≠ 0),
      Function.update_of_ne (by omega : i ≠ 2),Function.update_of_ne (by omega : i ≠ 3)] using hIx i hi

theorem highPartProgram_in_caller (before after : Program) (stop : Instruction)
    (N k source destination : ℕ) (p : Polynomial ℂ)
    (hp : p.degree < (N : WithBot ℕ)) (hSeparate : source+2*N ≤ destination)
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hN : initial.indices 1280 = N) (hK : initial.indices 1283 = k)
    (hS : initial.indices 1281 = source) (hD : initial.indices 1282 = destination)
    (hWords : ∀ i < N, readComplex initial.memory source i = p.coeff i) :
    ∃ ticks final, execute (embedProgram before highPartProgram after stop) ticks initial = some final ∧
      (embedProgram before highPartProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+26 ∧ final.indices 1284 = N-k ∧ final.indices 0 = N-k ∧
      (highPart k p).degree < ((N-k : ℕ) : WithBot ℕ) ∧
      (∀ i < N-k, readComplex final.memory destination i = (highPart k p).coeff i) ∧
      (∀ i < N, readComplex final.memory source i = p.coeff i) ∧
      (∀ x, x < destination ∨ destination+2*(N-k) ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 7 ≤ i → i ≠ 16 → i ≠ 17 → i ≠ 20 → i ≠ 1284 → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 11*(N-k)+16 := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hCount,hZero,hDegree,hOut,hOriginal,hMem,hIx,hReal,hCost⟩ :=
    highPartProgram_correct N k source destination p hp hSeparate {initial with pc := 0} rfl hN hK hS hD hWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before highPartProgram after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before highPartProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hCount,hZero,hDegree,hOut,hOriginal,hMem,hIx,hReal,hCost⟩

end NLAPolynomialHighPartMachine
end
