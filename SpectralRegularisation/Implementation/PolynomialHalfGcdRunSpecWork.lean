module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdBaseFrontierWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdAllocationBudgetWork

@[expose] public section

/-! Invariants for the whole SAME-code induction. NodeInputs describes
ordinary normalized-length coefficient buffers and available disjoint arena
space; the actual program still scans them. B is a proof bound on encoded
relative frame values, never a presumed scalar inverse or execution oracle.
NodeRun includes the actual trace. Only its base case is proved here. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdRunSpec
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdNodeSpec NLAPolynomialHalfGcdProgram

attribute [local irreducible] rootProgram address blockLengths

structure NodeInputs (radix B : ℕ) (f g : Polynomial ℂ) (initial : MachineState) : Prop where
  pc : initial.pc = 0
  first_nonzero : f ≠ 0
  degree_order : g.natDegree ≤ f.natDegree
  first_count : initial.indices 1500 = f.natDegree+1
  second_count : initial.indices 1501 ≤ f.natDegree+1
  second_support : g.degree < (initial.indices 1501 : WithBot ℕ)
  first_before : initial.indices 1502+2*(f.natDegree+1) ≤ initial.indices 1601
  second_before : initial.indices 1503+2*initial.indices 1501 ≤ initial.indices 1601
  first_words : ∀ i < f.natDegree+1,
    readComplex initial.memory (initial.indices 1600+initial.indices 1502) i = f.coeff i
  second_words : ∀ i < initial.indices 1501,
    readComplex initial.memory (initial.indices 1600+initial.indices 1503) i = g.coeff i
  arena_room : initial.indices 1600+initial.indices 1601+(10000*(radix+1))*(f.natDegree+1)^2 ≤ initial.indices 1605
  encoded_room : initial.indices 1601+(10000*(radix+1))*(f.natDegree+1)^2 ≤ B

structure NodeRun (radix B : ℕ) (f g : Polynomial ℂ) (initial : MachineState) (ticks : ℕ) (final : MachineState) : Prop where
  execution : execute (rootProgram radix) ticks initial = some final
  completed : Completed radix f g initial final
  frontier_bound : final.indices 1601 ≤ initial.indices 1601+(10000*(radix+1))*(f.natDegree+1)^2
  encoded_bound : final.indices 1601 ≤ B
  arena_bound : initial.indices 1600+final.indices 1601 ≤ initial.indices 1605
  memory_frame : ∀ x, (x < initial.indices 1600+initial.indices 1601 ∨ initial.indices 1600+final.indices 1601 ≤ x) →
    (x < initial.indices 1605+initial.indices 1590 ∨ initial.indices 1605+initial.indices 1590+39*(f.natDegree+1) ≤ x) →
    final.memory x = initial.memory x
  index_frame : ∀ i, 1700 ≤ i → final.indices i = initial.indices i
  register_frame : ∀ i, 54 ≤ i → final.registers i = initial.registers i

theorem base_node_run (radix B : ℕ) (f g : Polynomial ℂ) (initial : MachineState)
    (input : NodeInputs radix B f g initial) (hBase : g = 0 ∨ f.natDegree = 0) :
    ∃ ticks final, NodeRun radix B f g initial ticks final ∧
      ticks ≤ 12*((f.natDegree+1)+initial.indices 1501)+280 := by
  have firstSupport : f.degree < ((f.natDegree+1 : ℕ) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self f.natDegree)
  obtain ⟨ticks,final,run,completed,frontier,memory,index,register,cost⟩ :=
    NLAPolynomialHalfGcdBaseFrontier.base_completed_frontier radix (f.natDegree+1) (initial.indices 1501) f g
      firstSupport input.second_support input.first_nonzero input.degree_order hBase initial input.pc input.first_count rfl input.first_words input.second_words
  have squarePositive : 1 ≤ (f.natDegree+1)^2 := by nlinarith
  have eight : 8 ≤ (10000*(radix+1))*(f.natDegree+1)^2 := by
    have h := Nat.mul_le_mul_left (10000*(radix+1)) squarePositive
    omega
  have bound : final.indices 1601 ≤ initial.indices 1601+(10000*(radix+1))*(f.natDegree+1)^2 := by
    rw [frontier]
    exact Nat.add_le_add_left eight _
  refine ⟨ticks,final,?_,cost⟩
  refine {
    execution := run
    completed := completed
    frontier_bound := bound
    encoded_bound := bound.trans input.encoded_room
    arena_bound := ?_
    memory_frame := ?_
    index_frame := ?_
    register_frame := register }
  · have h := Nat.add_le_add_left bound (initial.indices 1600)
    exact h.trans (by simpa only [Nat.add_assoc] using input.arena_room)
  · intro x hx _
    rw [frontier] at hx
    exact memory x (by simpa only [Nat.add_assoc] using hx)
  · intro i hi
    exact index i (by omega)

end NLAPolynomialHalfGcdRunSpec
end
