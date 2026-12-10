module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdNodeGrowthWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdTimedTopWork

@[expose] public section

/-! Concrete SAME-code HGCD execution with the derived fast rate. The
ordinary input/room promises remain explicit; no recursive trace, product
backend, local-growth or clock certificate is an input to these endpoints. -/

noncomputable section
namespace NLAPolynomialHalfGcdFastBoundary
open DeterministicSpectralRegularisation Polynomial
open NLAPolynomialHalfGcdRunSpec NLAPolynomialHalfGcdProgram
open NLAPolynomialHalfGcdProductGrowth NLAPolynomialHalfGcdNodeGrowth

theorem fast_node_run (M B : ℕ) (hM : 0 < M) (f g : Polynomial ℂ) (initial : MachineState)
    (input : NodeInputs (2^M) B f g initial) :
    ∃ ticks final,NodeRun (2^M) B f g initial ticks final ∧
      (ticks:ℝ) ≤ rateConstant M*(logWidth B (f.natDegree+1))^2*((f.natDegree+1:ℕ):ℝ)^exponent M := by
  have radix : 2 ≤ 2^M := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  obtain ⟨ticks,final,run,cost⟩ := NLAPolynomialHalfGcdTimedWhole.timed_node_run (2^M) B radix f g initial input
  exact ⟨ticks,final,run,((Nat.cast_le (α := ℝ)).mpr cost).trans (clockTree_power_bound M B _ hM)⟩

theorem fast_top_halted (M B : ℕ) (hM : 0 < M) (f g : Polynomial ℂ) (initial : MachineState)
    (input : NodeInputs (2^M) B f g initial) (hCursor : initial.indices 1590 = 0) :
    ∃ ticks done final,NodeRun (2^M) B f g initial ticks done ∧
      execute (rootProgram (2^M)) (ticks+2) initial = some final ∧ Halted (rootProgram (2^M)) final ∧
      final.pc = address (2^M) 22 ∧ final.memory = done.memory ∧ final.registers = done.registers ∧
      (∀ i,i ≠ 1550 → final.indices i = done.indices i) ∧
      ((ticks+2:ℕ):ℝ) ≤ rateConstant M*(logWidth B (f.natDegree+1))^2*((f.natDegree+1:ℕ):ℝ)^exponent M+2 := by
  have radix : 2 ≤ 2^M := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  obtain ⟨ticks,done,final,run,execution,halted,pc,memory,registers,indices,cost⟩ :=
    NLAPolynomialHalfGcdTimedTop.top_halted_timed (2^M) B radix f g initial input hCursor
  refine ⟨ticks,done,final,run,execution,halted,pc,memory,registers,indices,?_⟩
  exact ((Nat.cast_le (α := ℝ)).mpr cost).trans (by
    push_cast
    have h := clockTree_power_bound M B (f.natDegree+1) hM
    push_cast at h
    linarith)

theorem fast_in_caller (before after : Program) (stop : Instruction)
    (M B : ℕ) (hM : 0 < M) (f g : Polynomial ℂ) (initial : MachineState)
    (hpc : initial.pc = before.length)
    (input : NodeInputs (2^M) B f g {initial with pc := 0}) (hCursor : initial.indices 1590 = 0) :
    ∃ ticks done final,NodeRun (2^M) B f g {initial with pc := 0} ticks done ∧
      execute (embedProgram before (rootProgram (2^M)) after stop) (ticks+2) initial = some final ∧
      (embedProgram before (rootProgram (2^M)) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+address (2^M) 22 ∧ final.memory = done.memory ∧ final.registers = done.registers ∧
      (∀ i,i ≠ 1550 → final.indices i = done.indices i) ∧
      ((ticks+2:ℕ):ℝ) ≤ rateConstant M*(logWidth B (f.natDegree+1))^2*((f.natDegree+1:ℕ):ℝ)^exponent M+2 := by
  have radix : 2 ≤ 2^M := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  obtain ⟨ticks,done,final,run,execution,stopFetched,pc,memory,registers,indices,cost⟩ :=
    NLAPolynomialHalfGcdTimedTop.top_in_caller_timed before after stop (2^M) B radix f g initial hpc input hCursor
  refine ⟨ticks,done,final,run,execution,stopFetched,pc,memory,registers,indices,?_⟩
  exact ((Nat.cast_le (α := ℝ)).mpr cost).trans (by
    push_cast
    have h := clockTree_power_bound M B (f.natDegree+1) hM
    push_cast at h
    linarith)

end NLAPolynomialHalfGcdFastBoundary
end
