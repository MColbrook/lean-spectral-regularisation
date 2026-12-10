module

public import SpectralRegularisation.Implementation.PositiveInverseRecursiveWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseBackend
open Matrix DeterministicSpectralRegularisation
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAPositiveInverseOperations
open NLAPositiveInverseRecursive NLAPositiveInverseControlFlow NLAMatrixMemoryRefinement NLAFastGramInverseRuntime
open scoped ComplexOrder

theorem positiveProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (level n base stack : ℕ) (hOrder : n = 2^level) (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 1100 = n) (hBase : s.indices 1200 = base) (hStack : s.indices 1201 = stack)
    (hDepth : s.indices 1202 = 0) (hPositive : (readMatrix s.memory base n).PosDef)
    (hSpace : arenaEnd q R base n ≤ stack) :
    ∃ ticks final, execute (inverseProgram scheme) ticks s = some final ∧ Halted (inverseProgram scheme) final ∧
      final.pc = address scheme 15 ∧ ticks ≤ inverseClock q R 2000 level+1 ∧
      readMatrix final.memory (output base n) n*readMatrix s.memory base n = 1 ∧
      readMatrix s.memory base n*readMatrix final.memory (output base n) n = 1 ∧
      (∀ a, (a < output base n ∨ arenaEnd q R base n ≤ a) →
        (a < stack ∨ stack+3*level ≤ a) → final.memory a = s.memory a) ∧
      (∀ i, 1250 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks,result,h⟩ := subtree_correct scheme hq level n hOrder base stack 0 s hpc hN hBase hStack hDepth hPositive hSpace
  obtain ⟨heGuard,hh⟩ := return_to_halt scheme result h.returned h.depth_eq h.one
  have he : execute (inverseProgram scheme) (ticks+1) s = some {result with pc := address scheme 15} := by
    rw [execute_add,h.execution,Option.bind_some]
    exact heGuard
  exact ⟨ticks+1,{result with pc := address scheme 15},he,hh,rfl,by have ht := h.clock;omega,
    h.inverse,mul_eq_one_comm.1 h.inverse,h.memory,h.indices,h.reals⟩

theorem positiveProgram_in_caller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (before after : Program) (stop : Instruction) (level n base stack : ℕ) (hOrder : n = 2^level)
    (s : MachineState) (hpc : s.pc = before.length)
    (hN : s.indices 1100 = n) (hBase : s.indices 1200 = base) (hStack : s.indices 1201 = stack)
    (hDepth : s.indices 1202 = 0) (hPositive : (readMatrix s.memory base n).PosDef)
    (hSpace : arenaEnd q R base n ≤ stack) :
    ∃ ticks final, execute (embedProgram before (inverseProgram scheme) after stop) ticks s = some final ∧
      (embedProgram before (inverseProgram scheme) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+address scheme 15 ∧ ticks ≤ inverseClock q R 2000 level+1 ∧
      readMatrix final.memory (output base n) n*readMatrix s.memory base n = 1 ∧
      readMatrix s.memory base n*readMatrix final.memory (output base n) n = 1 ∧
      (∀ a, (a < output base n ∨ arenaEnd q R base n ≤ a) →
        (a < stack ∨ stack+3*level ≤ a) → final.memory a = s.memory a) ∧
      (∀ i, 1250 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨ticks,result,he,hh,hp,ht,hLeft,hRight,hm,hi,hr⟩ := positiveProgram_correct scheme hq level n base stack hOrder
    source rfl hN hBase hStack hDepth hPositive hSpace
  have hStart : relocateState before.length source = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before (inverseProgram scheme) after stop ticks source result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before (inverseProgram scheme) after stop result hh,
    congrArg (before.length+·) hp,ht,hLeft,hRight,hm,hi,hr⟩

theorem positiveClock_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ ω, 2 < ω ∧ ω < p ∧ ∃ C > 0, ∀ (level n : ℕ), n = 2^level →
      (inverseClock q R 2000 level+1 : ℝ) ≤ C*(n:ℝ)^ω := by
  obtain ⟨ω,hTwo,hω,K,hK,hClock⟩ := inverseClock_strict_exponent q R 2000 p hq hRank hGap
  refine ⟨ω,hTwo,hω,K+1,by positivity,?_⟩
  intro level n hOrder
  have hn : 1 ≤ n := by rw [hOrder];exact Nat.one_le_pow _ _ (by decide)
  have hPower : (1:ℝ) ≤ (n:ℝ)^ω := Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
  have hBound : (inverseClock q R 2000 level:ℝ) ≤ K*(n:ℝ)^ω := by
    simpa only [hOrder,Nat.cast_pow,Nat.cast_ofNat] using hClock level
  linarith

end NLAPositiveInverseBackend
