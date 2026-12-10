module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdRawBaseWork
public import SpectralRegularisation.Implementation.PolynomialBalancedResultantWork

@[expose] public section

/-! Internal recursive postcondition. Its fields specify actual completed
data; no theorem assumes this structure in place of executing a child. The
base theorem below DERIVES it from the raw-array execution of the fixed code. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdNodeSpec
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdBounds
open NLAPolynomialHalfGcdPrefix NLAPolynomialBalancedHalfGcd NLAPolynomialBalancedResultant
open NLAPolynomialResultantPrefix
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

attribute [local irreducible] rootProgram address blockLengths

structure Completed (radix : ℕ) (f g : Polynomial ℂ) (initial final : MachineState) : Prop where
  pc : final.pc = address radix 5
  arena : final.indices 1600 = initial.indices 1600
  cursor : final.indices 1590 = initial.indices 1590
  stack : final.indices 1605 = initial.indices 1605
  frontier_mono : initial.indices 1601 ≤ final.indices 1601
  count_positive : 0 < final.indices 1609
  count_le_rank : final.indices 1609 ≤ f.natDegree+1
  matrix_before_frontier : final.indices 1608+8*final.indices 1609 ≤ final.indices 1601
  matrix_words : TransformWords final.memory (initial.indices 1600+final.indices 1608) (final.indices 1609)
    (partialTransform ((f.natDegree+1)/2) f g)
  matrix_support : ∀ r < 4, (NLAPolynomialMatrixJoin.entry (partialTransform ((f.natDegree+1)/2) f g) r).degree <
    (final.indices 1609 : WithBot ℕ)
  first_degree : final.indices 1620 = (act (partialTransform ((f.natDegree+1)/2) f g) f g).1.natDegree
  first_leading : word final 50 51 = (act (partialTransform ((f.natDegree+1)/2) f g) f g).1.leadingCoeff
  weight : word final 48 49 = prefixWeight ((f.natDegree+1)/2) f g
  parity_bound : final.indices 1621 ≤ 1
  determinant : determinant (partialTransform ((f.natDegree+1)/2) f g) = C (word final 52 53)
  determinant_sign : word final 52 53 = (-1:ℂ)^(final.indices 1621)

theorem completed_of_raw_base (radix N M : ℕ) (f g : Polynomial ℂ)
    (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) (hBase : g = 0 ∨ f.natDegree = 0)
    (initial : MachineState) (hpc : initial.pc = 0) (hN : initial.indices 1500 = N) (hM : initial.indices 1501 = M)
    (hFWords : ∀ i < N, readComplex initial.memory (initial.indices 1600+initial.indices 1502) i = f.coeff i)
    (hGWords : ∀ i < M, readComplex initial.memory (initial.indices 1600+initial.indices 1503) i = g.coeff i) :
    ∃ ticks final, execute (rootProgram radix) ticks initial = some final ∧ Completed radix f g initial final ∧
      (∀ x, x < initial.indices 1600+initial.indices 1601 ∨ initial.indices 1600+initial.indices 1601+8 ≤ x →
        final.memory x = initial.memory x) ∧
      (∀ i, 1630 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 54 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 12*(N+M)+280 := by
  classical
  obtain ⟨ticks,final,he,pcF,fetchF,ptrF,countF,frontF,degreeF,parityF,weightF,leadingF,detF,wordsF,memF,
    cursorF,arenaF,stackF,metaF,regF,costF⟩ :=
    NLAPolynomialHalfGcdRawBase.raw_base_to_completed radix N M f g hf hg hNonzero hOrder hBase
      initial hpc hN hM hFWords hGWords
  have transform : partialTransform ((f.natDegree+1)/2) f g = if g = 0 then identity else step (f/g) := by
    by_cases hz : g = 0
    · rw [partialTransform]
      simp [hz]
    · have hfn : f.natDegree = 0 := hBase.resolve_left hz
      have hgn : g.natDegree = 0 := by omega
      simpa [hfn,hz] using partial_constant_pair f g hz hgn
  have first : (act (partialTransform ((f.natDegree+1)/2) f g) f g).1 = if g = 0 then f else g := by
    rw [transform]
    by_cases hz : g = 0 <;> simp [hz,act_identity,act_division_step]
  have weightOne : prefixWeight ((f.natDegree+1)/2) f g = 1 := by
    by_cases hz : g = 0
    · exact prefixWeight_of_degree_lt _ f g ((stop_iff_degree_lt _ g).mp (Or.inl hz))
    · have hfn : f.natDegree = 0 := hBase.resolve_left hz
      have hgn : g.natDegree = 0 := by omega
      simpa [hfn] using constant_prefixWeight f g hfn hgn
  refine ⟨ticks,final,he,?_,memF,metaF,regF,costF⟩
  refine {
    pc := pcF
    arena := arenaF
    cursor := cursorF
    stack := stackF
    frontier_mono := ?_
    count_positive := ?_
    count_le_rank := ?_
    matrix_before_frontier := ?_
    matrix_words := ?_
    matrix_support := ?_
    first_degree := ?_
    first_leading := ?_
    weight := ?_
    parity_bound := ?_
    determinant := ?_
    determinant_sign := ?_ }
  · rw [frontF]
    omega
  · rw [countF]
    decide
  · rw [countF]
    omega
  · rw [ptrF,countF,frontF]
  · rw [ptrF,countF,transform]
    exact wordsF
  · intro r hr
    rw [countF,transform]
    by_cases hz : g = 0
    · simp only [hz,ite_true]
      interval_cases r <;> simp [NLAPolynomialMatrixJoin.entry,identity]
    · simp only [hz,ite_false]
      have hfn : f.natDegree = 0 := hBase.resolve_left hz
      have hgn : g.natDegree = 0 := by omega
      have bound : Bounded 0 (step (f/g)) := by simpa only [hfn,hgn,Nat.sub_self] using bounded_division_step f g hz
      have hlt : (0 : WithBot ℕ) < 1 := by norm_num
      obtain ⟨ha,hb,hc,hd⟩ := bound
      interval_cases r
      · exact ha.trans_lt hlt
      · exact hb.trans_lt hlt
      · exact hc.trans_lt hlt
      · exact hd.trans_lt hlt
  · rw [first]
    by_cases hz : g = 0
    · simpa [hz] using degreeF
    · have hfn : f.natDegree = 0 := hBase.resolve_left hz
      have hgn : g.natDegree = 0 := by omega
      simpa [hz,hgn] using degreeF
  · rw [first]
    by_cases hz : g = 0 <;> simpa [hz] using leadingF
  · rw [weightOne]
    exact weightF
  · rw [parityF]
    split <;> omega
  · rw [transform,detF]
    by_cases hz : g = 0 <;> simp [hz,determinant_identity,determinant_step]
  · rw [detF,parityF]
    by_cases hz : g = 0 <;> simp [hz]

end NLAPolynomialHalfGcdNodeSpec
end
