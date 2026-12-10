module

public import SpectralRegularisation.Implementation.MatrixRecursiveExecutionWork

@[expose] public section

noncomputable section
namespace NLAMatrixRadixPadding

open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

/-! Actual fixed-radix least-power padding from the ordinary raw dimension.
This program has no floor/log/exponentiation or real-to-Nat opcode. -/

def paddingProgram (q : ℕ) : Program := [
  .indexLiteral 64 1 1,
  .indexLiteral 1051 0 2,
  .indexLiteral 1052 q 3,
  .indexLiteral 1053 1 4,
  .indexBranchLT 64 1004 5 7,
  .indexMul 64 64 1052 6,
  .indexAdd 1051 1051 1053 4,
  .halt]

def stageState (s : MachineState) (q depth : ℕ) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update (Function.update
      (Function.update s.indices 64 (q^depth)) 1051 depth) 1052 q) 1053 1}

def finalState (s : MachineState) (q n : ℕ) : MachineState :=
  {stageState s q (Nat.clog q n) with pc := 7}

theorem paddingProgram_length (q : ℕ) : (paddingProgram q).length = 8 := rfl

theorem setup_execute (q : ℕ) (s : MachineState) (hpc : s.pc = 0) :
    execute (paddingProgram q) 4 s = some (stageState s q 0) := by
  simp [execute,step,paddingProgram,stageState,hpc]

theorem round_execute (q n depth : ℕ) (s : MachineState)
    (hN : s.indices 1004 = n) (hLess : q^depth < n) :
    execute (paddingProgram q) 3 (stageState s q depth) = some (stageState s q (depth+1)) := by
  simp [execute,step,paddingProgram,stageState,hN,hLess,pow_succ]
  funext i
  by_cases h64 : i = 64
  · subst i; simp
  by_cases h1051 : i = 1051
  · subst i; simp
  by_cases h1052 : i = 1052
  · subst i; simp
  by_cases h1053 : i = 1053
  · subst i; simp
  simp [h64,h1051,h1052,h1053]

theorem finish_execute (q n : ℕ) (hq : 2 ≤ q) (s : MachineState) (hN : s.indices 1004 = n) :
    execute (paddingProgram q) 1 (stageState s q (Nat.clog q n)) = some (finalState s q n) := by
  have hNot : ¬ q^(Nat.clog q n) < n := by
    have h := Nat.le_pow_clog (by omega : 1 < q) n
    omega
  simp [execute,step,paddingProgram,stageState,finalState,hN,hNot]

theorem loop_execute (q n depth : ℕ) (hq : 2 ≤ q) (hDepth : depth ≤ Nat.clog q n)
    (s : MachineState) (hN : s.indices 1004 = n) :
    execute (paddingProgram q) (3*(Nat.clog q n-depth)+1) (stageState s q depth) =
      some (finalState s q n) := by
  by_cases hEnd : depth = Nat.clog q n
  · subst depth
    simpa using finish_execute q n hq s hN
  · have hLess : depth < Nat.clog q n := by omega
    have hPower := Nat.pow_lt_of_lt_clog hLess
    have hRound := round_execute q n depth s hN hPower
    have hTail := loop_execute q n (depth+1) hq (by omega) s hN
    have hTicks : 3*(Nat.clog q n-depth)+1 = 3+(3*(Nat.clog q n-(depth+1))+1) := by omega
    rw [hTicks,execute_add,hRound,Option.bind_some]
    exact hTail
termination_by Nat.clog q n-depth
decreasing_by omega

theorem paddingProgram_correct (q n : ℕ) (hq : 2 ≤ q) (s : MachineState)
    (hpc : s.pc = 0) (hN : s.indices 1004 = n) :
    execute (paddingProgram q) (3*Nat.clog q n+5) s = some (finalState s q n) ∧
      Halted (paddingProgram q) (finalState s q n) ∧
      (finalState s q n).indices 64 = q^(Nat.clog q n) ∧
      (finalState s q n).indices 1051 = Nat.clog q n ∧
      n ≤ (finalState s q n).indices 64 ∧
      (finalState s q n).indices 64 < q*max 1 n ∧
      (finalState s q n).memory = s.memory ∧
      (finalState s q n).registers = s.registers ∧
      (∀ i, i ∉ [64,1051,1052,1053] → (finalState s q n).indices i = s.indices i) := by
  have hSetup := setup_execute q s hpc
  have hLoop := loop_execute q n 0 hq (by omega) s hN
  have hTicks : 3*Nat.clog q n+5 = 4+(3*(Nat.clog q n-0)+1) := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,rfl,rfl,?_⟩
  · rw [hTicks,execute_add,hSetup,Option.bind_some]
    exact hLoop
  · simp [Halted,paddingProgram,finalState]
  · simp [finalState,stageState]
  · simp [finalState,stageState]
  · simpa [finalState,stageState] using Nat.le_pow_clog (by omega : 1 < q) n
  · simpa [finalState,stageState,NLAFixedRankMatrixRecursion.paddedOrder] using
      NLAFixedRankMatrixRecursion.paddedOrder_lt q n hq
  · intro i hi
    simp only [List.mem_cons,List.mem_singleton,not_or] at hi
    simp [finalState,stageState,Function.update_of_ne hi.1,Function.update_of_ne hi.2.1,
      Function.update_of_ne hi.2.2.1,Function.update_of_ne hi.2.2.2.1]


theorem paddingProgram_linear_clock (q n : ℕ) (hq : 2 ≤ q) :
    3*Nat.clog q n+5 ≤ 3*n+5 := by
  have hPower : n ≤ q^n := (Nat.lt_pow_self (by omega : 1 < q) : n < q^n).le
  have hDepth := Nat.clog_le_of_le_pow hPower
  omega

theorem paddingProgram_in_caller (before after : Program) (stop : Instruction)
    (q n : ℕ) (hq : 2 ≤ q) (initial : MachineState)
    (hpc : initial.pc = before.length) (hN : initial.indices 1004 = n) :
    ∃ final, execute (embedProgram before (paddingProgram q) after stop) (3*Nat.clog q n+5) initial = some final ∧
      (embedProgram before (paddingProgram q) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+7 ∧ final.indices 64 = q^(Nat.clog q n) ∧
      final.indices 1051 = Nat.clog q n ∧ n ≤ final.indices 64 ∧ final.indices 64 < q*max 1 n ∧
      final.memory = initial.memory ∧ final.registers = initial.registers ∧
      (∀ i, i ∉ [64,1051,1052,1053] → final.indices i = initial.indices i) := by
  let start : MachineState := {initial with pc := 0}
  obtain ⟨he,hh,hPower,hDepth,hNLe,hCap,hMemory,hRegisters,hIndices⟩ :=
    paddingProgram_correct q n hq start rfl hN
  have hStart : relocateState before.length start = initial := by
    cases initial
    simp_all only [start,relocateState,Nat.add_zero]
  refine ⟨relocateState before.length (finalState start q n),?_,?_,rfl,hPower,hDepth,hNLe,hCap,
    hMemory,hRegisters,hIndices⟩
  · have h := embedProgram_execute before (paddingProgram q) after stop (3*Nat.clog q n+5)
      start (finalState start q n) he
    rw [hStart] at h
    exact h
  · exact embedProgram_halt_target before (paddingProgram q) after stop (finalState start q n) hh

end NLAMatrixRadixPadding

