module

public import SpectralRegularisation.Implementation.PositivePowerComparisonWork
public import SpectralRegularisation.Implementation.DyadicRootBracketWork

@[expose] public section

noncomputable section

set_option maxRecDepth 8192

namespace NLADyadicGreedyBracketMachine

open DeterministicSpectralRegularisation NLAScalarIntegerPower
open NLAPositivePowerComparison NLADyadicRootBracket

/-- A specification of descending through the constructed factor array.
    The target r is a proof parameter only; the program tests actual powers. -/
def scanFactors (r : ℝ) : ℕ → ℝ → ℝ
  | 0,u => u
  | n+1,u => scanFactors r n (greedyStep r (dyadicFactor n) u)

theorem scanFactors_eq_descendUpper (r : ℝ) (k : ℕ) (u : ℝ) :
    scanFactors r (k+1) u = descendUpper r k u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => exact ih _

def greedyPrefix : Program := [
  .indexLiteral 131 1 1,
  .indexLiteral 132 0 2,
  .indexAdd 130 120 132 3,
  .literal 201 64 4,
  .literal 17 1 5,
  .indexBranchLT 132 130 6 40,
  .indexSub 130 130 131 7,
  .indexAdd 133 125 130 8,
  .read 202 133 9,
  .mul 12 201 202 10]

def greedyAfter : Program := [
  .copy 201 12 39,
  .copy 201 201 39,
  .indexLiteral 132 0 5,
  .halt]

def greedyProgram : Program :=
  embedProgram greedyPrefix compareProgram greedyAfter (.branchLT 6 17 38 37)

theorem greedyProgram_length : greedyProgram.length = 41 := by decide

def readyState (s : MachineState) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update (Function.update s.indices 131 1) 132 0) 130 (s.indices 120)
    registers := Function.update (Function.update s.registers 201 64) 17 1}

theorem readyState_execute (s : MachineState) (hpc : s.pc = 0) :
    execute greedyProgram 5 s = some (readyState s) := by
  simp [execute,step,greedyProgram,greedyPrefix,embedProgram,hpc,readyState]

def candidateState (s : MachineState) : MachineState :=
  let j := s.indices 130-1
  let f := s.memory (s.indices 125+j)
  {s with
    pc := 10
    indices := Function.update (Function.update s.indices 130 j) 133 (s.indices 125+j)
    registers := Function.update (Function.update s.registers 202 f) 12 (s.registers 201*f)}

theorem candidateState_execute (s : MachineState) (hpc : s.pc = 6) (hOne : s.indices 131 = 1) :
    execute greedyProgram 4 s = some (candidateState s) := by
  simp [execute,step,greedyProgram,greedyPrefix,embedProgram,hpc,hOne,candidateState]

def upperUpdated (r : ℝ) (s : MachineState) : MachineState :=
  {s with
    pc := 39
    registers := Function.update s.registers 201
      (if r ≤ s.registers 12 then s.registers 12 else s.registers 201)}

theorem upperUpdated_execute (p : ℕ) (hp : 0 < p) (r : ℝ) (s : MachineState)
    (hpc : s.pc = 36) (hOne : s.registers 17 = 1) (hRoot : 0 ≤ r)
    (hCandidate : 0 ≤ s.registers 12) (hA : s.registers 10 = r^p)
    (hFlag : s.registers 6 = (if s.registers 12^p < s.registers 10 then 0 else 1)) :
    execute greedyProgram 2 s = some (upperUpdated r s) := by
  by_cases h : r ≤ s.registers 12
  · have hPow := (pow_le_pow_iff_left₀ hRoot hCandidate (Nat.ne_of_gt hp)).mpr h
    have hFlag' : s.registers 6 = 1 := by rw [hFlag,hA,if_neg (not_lt.mpr hPow)]
    simp [execute,step,greedyProgram,greedyPrefix,greedyAfter,compareProgram,
      comparePrefix,compareAfter,powerProgram,embedProgram,relocateInstruction,hpc,hOne,
      hFlag',upperUpdated,h]
  · have hPow : s.registers 12^p < r^p := by
      apply lt_of_not_ge
      intro hn
      exact h ((pow_le_pow_iff_left₀ hRoot hCandidate (Nat.ne_of_gt hp)).mp hn)
    have hFlag' : s.registers 6 = 0 := by rw [hFlag,hA,if_pos hPow]
    simp [execute,step,greedyProgram,greedyPrefix,greedyAfter,compareProgram,
      comparePrefix,compareAfter,powerProgram,embedProgram,relocateInstruction,hpc,hOne,
      hFlag',upperUpdated,h]

theorem greedy_body_correct (p : ℕ) (hp : 0 < p) (r : ℝ) (j base : ℕ)
    (s : MachineState) (hpc : s.pc = 6) (hCounter : s.indices 130 = j+1)
    (hOne : s.indices 131 = 1) (hBase : s.indices 125 = base)
    (hTable : s.memory (base+j) = dyadicFactor j)
    (hP : s.registers 11 = (p : ℝ)) (hA : s.registers 10 = r^p)
    (hRealOne : s.registers 17 = 1) (hRoot : 0 ≤ r) (hUpper : 0 < s.registers 201) :
    ∃ steps final, execute greedyProgram steps s = some final ∧ final.pc = 39 ∧
      final.indices 130 = j ∧ final.registers 201 = greedyStep r (dyadicFactor j) (s.registers 201) ∧
      final.memory = s.memory ∧
      (∀ i, 5 ≤ i → i ≠ 130 → i ≠ 133 → final.indices i = s.indices i) ∧
      (∀ i, 7 ≤ i → i ≠ 12 → i ≠ 201 → i ≠ 202 → final.registers i = s.registers i) ∧
      steps ≤ 13*Nat.clog 2 (p+1)+20 := by
  have hCandidate := candidateState_execute s hpc hOne
  have hF : s.memory (s.indices 125+(s.indices 130-1)) = dyadicFactor j := by
    simpa [hBase,hCounter] using hTable
  obtain ⟨t,c,hRun,hStop,hPc,hPower,hFlag,hMem,hIx,hReg,ht⟩ :=
    compareProgram_in_caller greedyPrefix greedyAfter (.branchLT 6 17 38 37) p
      (candidateState s) rfl (by simpa [candidateState] using hP)
  change execute greedyProgram t (candidateState s) = some c at hRun
  have hPc36 : c.pc = 36 := by simpa [greedyPrefix] using hPc
  have hSame (i : ℕ) (hi : 7 ≤ i) (hi12 : i ≠ 12) (hi202 : i ≠ 202) :
      c.registers i = s.registers i := by
    rw [hReg i hi]
    simp [candidateState,Function.update_of_ne hi12,Function.update_of_ne hi202]
  have hC12 : c.registers 12 = s.registers 201*dyadicFactor j := by
    simpa [candidateState,hF] using hReg 12 (by omega)
  have hFlag' : c.registers 6 = (if c.registers 12^p < c.registers 10 then 0 else 1) := by
    rw [hC12,hSame 10 (by omega) (by omega) (by omega)]
    simpa [candidateState,hF] using hFlag
  have hFinish := upperUpdated_execute p hp r c hPc36
    ((hSame 17 (by omega) (by omega) (by omega)).trans hRealOne) hRoot
    (by rw [hC12]; exact (mul_pos hUpper (dyadicFactor_positive j)).le)
    ((hSame 10 (by omega) (by omega) (by omega)).trans hA) hFlag'
  have hTrace : execute greedyProgram (4+t+2) s = some (upperUpdated r c) := by
    rw [execute_add,execute_add,hCandidate,Option.bind_some,hRun,Option.bind_some]
    exact hFinish
  refine ⟨4+t+2,upperUpdated r c,hTrace,rfl,?_,?_,hMem,?_,?_,by omega⟩
  · simpa [upperUpdated,candidateState,hCounter] using hIx 130 (by omega)
  · simp [upperUpdated,hC12,hSame 201 (by omega) (by omega) (by omega),greedyStep]
  · intro i hi hi130 hi133
    change c.indices i = s.indices i
    rw [hIx i hi]
    simp [candidateState,Function.update_of_ne hi130,Function.update_of_ne hi133]
  · intro i hi hi12 hi201 hi202
    simp only [upperUpdated,Function.update_of_ne hi201]
    exact hSame i hi hi12 hi202

def returnState (s : MachineState) : MachineState :=
  {s with pc := 5,indices := Function.update s.indices 132 0}

theorem returnState_execute (s : MachineState) (hpc : s.pc = 39) :
    execute greedyProgram 1 s = some (returnState s) := by
  simp [execute,step,greedyProgram,greedyPrefix,greedyAfter,compareProgram,
    comparePrefix,compareAfter,powerProgram,embedProgram,relocateInstruction,hpc,returnState]

theorem greedy_loop (p : ℕ) (hp : 0 < p) (r : ℝ) (hRoot : 0 ≤ r)
    (remaining base : ℕ) (s : MachineState) (hpc : s.pc = 5)
    (hCounter : s.indices 130 = remaining) (hOne : s.indices 131 = 1)
    (hZero : s.indices 132 = 0) (hBase : s.indices 125 = base)
    (hTable : ∀ j, j < remaining → s.memory (base+j) = dyadicFactor j)
    (hP : s.registers 11 = (p : ℝ)) (hA : s.registers 10 = r^p)
    (hRealOne : s.registers 17 = 1) (hUpper : 0 < s.registers 201) :
    ∃ steps final, execute greedyProgram steps s = some final ∧ final.pc = 40 ∧
      final.indices 130 = 0 ∧ final.registers 201 = scanFactors r remaining (s.registers 201) ∧
      final.memory = s.memory ∧
      (∀ i, 5 ≤ i → i ≠ 130 → i ≠ 133 → final.indices i = s.indices i) ∧
      (∀ i, 7 ≤ i → i ≠ 12 → i ≠ 201 → i ≠ 202 → final.registers i = s.registers i) ∧
      steps ≤ remaining*(13*Nat.clog 2 (p+1)+22)+1 := by
  induction remaining generalizing s with
  | zero =>
    refine ⟨1,{s with pc := 40},?_,rfl,hCounter,rfl,rfl,?_,?_,by simp⟩
    · simp [execute,step,greedyProgram,greedyPrefix,embedProgram,hpc,hZero,hCounter]
    · intro i hi hi130 hi133; rfl
    · intro i hi hi12 hi201 hi202; rfl
  | succ j ih =>
    have hGuard : execute greedyProgram 1 s = some {s with pc := 6} := by
      simp [execute,step,greedyProgram,greedyPrefix,embedProgram,hpc,hZero,hCounter]
    obtain ⟨t,b,hBody,hPc,hCountB,hUpperB,hMemB,hIxB,hRegB,ht⟩ :=
      greedy_body_correct p hp r j base {s with pc := 6} rfl hCounter hOne hBase
        (hTable j (by omega)) hP hA hRealOne hRoot hUpper
    have hReturn := returnState_execute b hPc
    have hOne' : (returnState b).indices 131 = 1 := by
      simpa [returnState] using (hIxB 131 (by omega) (by omega) (by omega)).trans hOne
    have hBase' : (returnState b).indices 125 = base := by
      simpa [returnState] using (hIxB 125 (by omega) (by omega) (by omega)).trans hBase
    have hNextUpper : 0 < (returnState b).registers 201 := by
      change 0 < b.registers 201
      rw [hUpperB]
      by_cases h : r ≤ s.registers 201*dyadicFactor j
      · simp only [greedyStep,if_pos h]; exact mul_pos hUpper (dyadicFactor_positive j)
      · simpa [greedyStep,h] using hUpper
    have hNextP : (returnState b).registers 11 = (p : ℝ) :=
      (hRegB 11 (by omega) (by omega) (by omega) (by omega)).trans hP
    have hNextA : (returnState b).registers 10 = r^p :=
      (hRegB 10 (by omega) (by omega) (by omega) (by omega)).trans hA
    have hNextOne : (returnState b).registers 17 = 1 :=
      (hRegB 17 (by omega) (by omega) (by omega) (by omega)).trans hRealOne
    obtain ⟨tr,final,hRest,hPcF,hCountF,hUpperF,hMemF,hIxF,hRegF,hCostF⟩ :=
      ih (returnState b) rfl (by simpa [returnState] using hCountB) hOne'
        (by simp [returnState]) hBase' (by intro k hk; change b.memory _ = _; rw [hMemB]; exact hTable k (by omega))
        hNextP hNextA hNextOne hNextUpper
    have hTrace : execute greedyProgram (1+t+1+tr) s = some final := by
      rw [execute_add,execute_add,execute_add,hGuard,Option.bind_some,hBody,Option.bind_some,hReturn,Option.bind_some]
      exact hRest
    refine ⟨1+t+1+tr,final,hTrace,hPcF,hCountF,?_,hMemF.trans hMemB,?_,?_,by nlinarith⟩
    · change final.registers 201 = scanFactors r j (b.registers 201) at hUpperF
      simpa only [hUpperB,scanFactors] using hUpperF
    · intro i hi hi130 hi133
      rw [hIxF i hi hi130 hi133]
      by_cases h132 : i = 132
      · subst i; simp [returnState,hZero]
      · simp only [returnState,Function.update_of_ne h132]
        exact hIxB i hi hi130 hi133
    · intro i hi hi12 hi201 hi202
      exact (hRegF i hi hi12 hi201 hi202).trans (hRegB i hi hi12 hi201 hi202)

theorem greedyProgram_correct (p : ℕ) (hp : 0 < p) (r : ℝ) (hRoot : 0 ≤ r)
    (N base : ℕ) (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 120 = N) (hBase : initial.indices 125 = base)
    (hTable : ∀ j, j < N → initial.memory (base+j) = dyadicFactor j)
    (hP : initial.registers 11 = (p : ℝ)) (hA : initial.registers 10 = r^p) :
    ∃ steps final, execute greedyProgram steps initial = some final ∧ Halted greedyProgram final ∧
      final.pc = 40 ∧ final.indices 130 = 0 ∧ final.registers 201 = scanFactors r N 64 ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → i ≠ 130 → i ≠ 131 → i ≠ 132 → i ≠ 133 →
        final.indices i = initial.indices i) ∧
      (∀ i, 7 ≤ i → i ≠ 12 → i ≠ 17 → i ≠ 201 → i ≠ 202 →
        final.registers i = initial.registers i) ∧
      (∀ i, i = 120 ∨ i = 125 → final.indices i = initial.indices i) ∧
      steps ≤ N*(13*Nat.clog 2 (p+1)+22)+6 := by
  have hSetup := readyState_execute initial hpc
  obtain ⟨t,final,hLoop,hPc,hCount,hUpper,hMem,hIx,hReg,ht⟩ :=
    greedy_loop p hp r hRoot N base (readyState initial) rfl
      (by simpa [readyState] using hN) (by simp [readyState]) (by simp [readyState])
      (by simpa [readyState] using hBase) hTable (by simpa [readyState] using hP)
      (by simpa [readyState] using hA) (by simp [readyState]) (by norm_num [readyState])
  have hTrace := NLAScalarTrialSelector.execute_trans greedyProgram 5 t initial (readyState initial) final hSetup hLoop
  refine ⟨5+t,final,hTrace,?_,hPc,hCount,?_,hMem,?_,?_,?_,by omega⟩
  · simp [Halted,hPc,greedyProgram,greedyPrefix,greedyAfter,compareProgram,
      comparePrefix,compareAfter,powerProgram,embedProgram,relocateInstruction]
  · simpa [readyState] using hUpper
  · intro i hi hi130 hi131 hi132 hi133
    rw [hIx i hi hi130 hi133]
    simp [readyState,Function.update_of_ne hi130,
      Function.update_of_ne hi131,Function.update_of_ne hi132]
  · intro i hi hi12 hi17 hi201 hi202
    rw [hReg i hi hi12 hi201 hi202]
    simp [readyState,Function.update_of_ne hi17,Function.update_of_ne hi201]
  · intro i hi
    rcases hi with rfl|rfl <;> rw [hIx _ (by omega) (by omega) (by omega)] <;> simp [readyState]

theorem greedyProgram_in_caller (before after : Program) (stop : Instruction)
    (p : ℕ) (hp : 0 < p) (r : ℝ) (hRoot : 0 ≤ r) (N base : ℕ)
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hN : initial.indices 120 = N) (hBase : initial.indices 125 = base)
    (hTable : ∀ j, j < N → initial.memory (base+j) = dyadicFactor j)
    (hP : initial.registers 11 = (p : ℝ)) (hA : initial.registers 10 = r^p) :
    ∃ steps final, execute (embedProgram before greedyProgram after stop) steps initial = some final ∧
      (embedProgram before greedyProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+40 ∧ final.indices 130 = 0 ∧
      final.registers 201 = scanFactors r N 64 ∧ final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → i ≠ 130 → i ≠ 131 → i ≠ 132 → i ≠ 133 →
        final.indices i = initial.indices i) ∧
      (∀ i, 7 ≤ i → i ≠ 12 → i ≠ 17 → i ≠ 201 → i ≠ 202 →
        final.registers i = initial.registers i) ∧
      (∀ i, i = 120 ∨ i = 125 → final.indices i = initial.indices i) ∧
      steps ≤ N*(13*Nat.clog 2 (p+1)+22)+6 := by
  obtain ⟨t,final,hRun,hHalt,hPc,hCount,hUpper,hMem,hIx,hReg,hInputs,ht⟩ :=
    greedyProgram_correct p hp r hRoot N base {initial with pc := 0} rfl hN hBase hTable hP hA
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before greedyProgram after stop t {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨t,relocateState before.length final,hAll,
    embedProgram_halt_target before greedyProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hCount,hUpper,hMem,hIx,hReg,hInputs,ht⟩

theorem greedyProgram_bracket (p : ℕ) (hp : 0 < p) (r : ℝ) (B base : ℕ)
    (hSmall : (1/2 : ℝ)^B < r) (hLarge : r ≤ 64) (initial : MachineState)
    (hpc : initial.pc = 0) (hN : initial.indices 120 = Nat.clog 2 (B+6)+1)
    (hBase : initial.indices 125 = base)
    (hTable : ∀ j, j < Nat.clog 2 (B+6)+1 → initial.memory (base+j) = dyadicFactor j)
    (hP : initial.registers 11 = (p : ℝ)) (hA : initial.registers 10 = r^p) :
    ∃ steps final, execute greedyProgram steps initial = some final ∧ Halted greedyProgram final ∧
      final.registers 201 = coarseBinUpper r B ∧ final.registers 201 / 2 < r ∧
      r ≤ final.registers 201 ∧ final.registers 201 ≤ 64 ∧
      steps ≤ (Nat.clog 2 (B+6)+1)*(13*Nat.clog 2 (p+1)+22)+6 := by
  have hr : 0 < r := (pow_pos (by norm_num : (0 : ℝ) < 1/2) B).trans hSmall
  obtain ⟨t,final,hRun,hHalt,hPc,hCount,hUpper,hMem,hIx,hReg,hInputs,ht⟩ :=
    greedyProgram_correct p hp r hr.le (Nat.clog 2 (B+6)+1) base initial hpc hN hBase hTable hP hA
  have hUpper' : final.registers 201 = coarseBinUpper r B := by
    simpa [scanFactors_eq_descendUpper,coarseBinUpper] using hUpper
  obtain ⟨j,hj,hL,hU,hCap⟩ := coarseBin_certificate r B hSmall hLarge
  exact ⟨t,final,hRun,hHalt,hUpper',by simpa [hUpper'] using hL,
    by simpa [hUpper'] using hU,by simpa [hUpper'] using hCap,ht⟩

end NLADyadicGreedyBracketMachine

end
