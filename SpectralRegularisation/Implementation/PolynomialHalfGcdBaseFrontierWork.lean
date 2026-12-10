module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdNodeSpecWork

@[expose] public section

/-! Retain the exact allocation equation from the author's raw-base
Completed proof. Frozen source, algorithm and all prior fields stay unchanged;
this stronger ABI supplies the base of the global arena induction. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdBaseFrontier
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdBounds
open NLAPolynomialHalfGcdPrefix NLAPolynomialBalancedHalfGcd NLAPolynomialBalancedResultant
open NLAPolynomialResultantPrefix NLAPolynomialHalfGcdNodeSpec
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)
attribute [local irreducible] rootProgram address blockLengths

theorem base_completed_frontier (radix N M : ℕ) (f g : Polynomial ℂ)
    (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) (hBase : g = 0 ∨ f.natDegree = 0)
    (initial : MachineState) (hpc : initial.pc = 0) (hN : initial.indices 1500 = N) (hM : initial.indices 1501 = M)
    (hFWords : ∀ i < N, readComplex initial.memory (initial.indices 1600+initial.indices 1502) i = f.coeff i)
    (hGWords : ∀ i < M, readComplex initial.memory (initial.indices 1600+initial.indices 1503) i = g.coeff i) :
    ∃ ticks final, execute (rootProgram radix) ticks initial = some final ∧ Completed radix f g initial final ∧ final.indices 1601 = initial.indices 1601+8 ∧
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
  refine ⟨ticks,final,he,?_,frontF,memF,metaF,regF,costF⟩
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


end NLAPolynomialHalfGcdBaseFrontier
end
