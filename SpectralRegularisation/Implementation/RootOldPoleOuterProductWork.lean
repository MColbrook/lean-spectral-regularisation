module

public import SpectralRegularisation.Implementation.UniformThinProductRootWork
public import SpectralRegularisation.Implementation.RootSeedDualRowsMeaningWork

@[expose] public section

/-! Attributed reuse of the existing actual uniform thin-product program,
specialized to inner dimension one. This gives an ordinary quadratic outer
product for arbitrary stored complex vectors, with no matrix/norm/trace
oracle. The existing execution proof receives zero repeated proof credit;
the exact width-one clock and word-meaning bridges are checked here. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleOuterProduct
open DeterministicSpectralRegularisation Matrix NLAPolynomialDegree NLAMatrixMemoryRefinement
  NLAUniformThinProductRoot NLAUniformThinProductSetup NLAUniformThinProductGridLoops
  NLAUniformThinProductProgram NLAThinProductBlocking NLAUniformThinProductGridInvariant

def coefficient (q R : ℕ) : ℕ := iterationClock q R 1+124

theorem clock_width_one (q R n : ℕ) : rootClock q R n 1 ≤ coefficient q R*(n+1)^2 := by
  simp only [rootClock,show (1:ℕ)≠0 by decide,ite_false,positiveClock,paddedOrder,
    blockCount,Nat.add_sub_cancel,Nat.div_one,Nat.mul_one,coefficient]
  have hCN : 0 ≤ iterationClock q R 1*n := Nat.zero_le _
  have hC : 0 ≤ iterationClock q R 1 := Nat.zero_le _
  have hN : 0 ≤ n := Nat.zero_le _
  have hNN : 0 ≤ n*n := Nat.zero_le _
  nlinarith only [hCN,hC,hN,hNN]

theorem width_one_entries (n left right : ℕ) (memory : ℕ → ℝ) (i j : Fin n) :
    (NLAThinTileInputs.readLeft memory left n 1*NLAThinTileInputs.readRight memory right n 1) i j=
      readComplex memory left i.val*readComplex memory right j.val := by
  simp [Matrix.mul_apply,NLAThinTileInputs.readLeft,NLAThinTileInputs.readRight,
    NLARectangularTileGeometry.readCell,NLARectangularTileGeometry.address,readComplex]

theorem thinProductProgram_width_one_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (hq : 2 ≤ q) (n left right output : ℕ) (initial : MachineState) (hp : initial.pc=0)
    (h : RawInputs n 1 left right output initial) :
    ∃ ticks final,execute (thinProductProgram scheme) ticks initial=some final ∧
      Halted (thinProductProgram scheme) final ∧ RawInputs n 1 left right output final ∧
      (∀ i j : Fin n,readComplex final.memory output (i.val*n+j.val)=
        readComplex initial.memory left i.val*readComplex initial.memory right j.val) ∧
      ticks ≤ coefficient q R*(n+1)^2 ∧
      (∀ a,(a < output ∨ output+2*n*n ≤ a) →
        (a < freshBase n 1 left right output ∨ workspaceEnd q R n 1 left right output ≤ a) →
        final.memory a=initial.memory a) ∧
      (∀ i,1630 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,9 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨ticks,final,he,hh,hpc,ht,hWords,hRaw,hm,hi,hr⟩ :=
    thinProductProgram_correct scheme hq n 1 left right output initial hp h
  refine ⟨ticks,final,he,hh,hRaw,?_,ht.trans (clock_width_one q R n),hm,hi,hr⟩
  intro i j
  have hValue := congrFun (congrFun hWords i) j
  rw [NLARootSeedDualRowsMeaning.readMatrix_entry] at hValue
  exact hValue.trans (width_one_entries n left right initial.memory i j)

end NLARootOldPoleOuterProduct
end
