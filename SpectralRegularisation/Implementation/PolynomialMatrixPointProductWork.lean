module

public import SpectralRegularisation.Implementation.PolynomialMatrixPointGatherWork
public import SpectralRegularisation.Implementation.PolynomialMatrixPointMultiplyWork
public import SpectralRegularisation.Implementation.PolynomialMatrixPointMemoryWork

@[expose] public section

noncomputable section
namespace NLAPolynomialMatrixPointProduct
open Matrix DeterministicSpectralRegularisation
open NLAPolynomialMatrixPointProgram NLAPolynomialMatrixPointLayout NLAPolynomialMatrixPointData
open NLAPolynomialMatrixPointGather NLAPolynomialMatrixPointMultiply NLAPolynomialMatrixPointMemory

/-- Both matrices are actually gathered from entry-major ordinary value
tables and the checked square backend writes the current point's product. -/
theorem point_product_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (k m a b output t : ℕ) (s : MachineState) (hpc : s.pc=address scheme 2)
    (hc : Cached k m a b output t s) (ht : t<m)
    (hA : valuesEnd a k m ≤ output) (hB : valuesEnd b k m ≤ output) :
    ∃ ticks u, execute (pointProgram scheme) ticks s=some u ∧ u.pc=address scheme 8 ∧
      ticks ≤ NLAUniformMatrixRoot.rootClock q R k+22*(k*k)+34 ∧
      Cached k m a b output t u ∧
      NLAMatrixMemoryRefinement.readMatrix u.memory (pointBase output k t) k=
        pointMatrix s.memory a k m t*pointMatrix s.memory b k m t ∧
      (∀ z, (z<pointBase output k t ∨ pointBase output k t+2*k*k ≤ z) →
        (z<temporaryA output k m ∨ endAddress q R output k m ≤ z) → u.memory z=s.memory z) ∧
      (∀ i, 9540 ≤ i → u.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → u.registers i=s.registers i) := by
  obtain ⟨ta,sa,hea,hpca,hta,hca,hLeft,hMemA,hIdxA,hRealsA⟩ :=
    gatherA_execute scheme k m a b output t s hpc hc ht hA
  obtain ⟨tb,sb,heb,hpcb,htb,hcb,hRight,hMemB,hIdxB,hRealsB⟩ :=
    gatherB_execute scheme k m a b output t sa hpca hca ht hB
  have hTmp : output ≤ temporaryA output k m := by
    dsimp only [temporaryA,valuesEnd]
    omega
  have hPointB : pointMatrix sa.memory b k m t=pointMatrix s.memory b k m t := by
    apply pointMatrix_congr s.memory sa.memory b k m t output ht hB
    intro z hz
    exact hMemA z (Or.inl (by omega))
  have hLeftKept :
      NLAMatrixMemoryRefinement.readMatrix sb.memory (temporaryA output k m) k=
        NLAMatrixMemoryRefinement.readMatrix sa.memory (temporaryA output k m) k := by
    apply readMatrix_congr sa.memory sb.memory (temporaryA output k m) k
    intro z hz0 hz1
    apply hMemB z
    left
    have hsep := squares_separate output k m
    nlinarith
  obtain ⟨tm,u,hem,hpcu,htm,hcu,hProduct,hMemM,hIdxM,hRealsM⟩ :=
    matrix_execute scheme hq k m a b output t sb hpcb hcb ht
  have hExec : execute (pointProgram scheme) (ta+tb+tm) s=some u := by
    rw [execute_add,execute_add,hea,Option.bind_some,heb,Option.bind_some]
    exact hem
  refine ⟨ta+tb+tm,u,hExec,hpcu,by omega,hcu,?_,?_,?_,?_⟩
  · rw [hProduct,hLeftKept,hLeft,hRight,hPointB]
  · intro z hz hza
    have hEnd := squares_before_endAddress q R output k m
    have hArena := temporaryA_le_arena output k m
    have hzM : z<arena output k m ∨ endAddress q R output k m ≤ z := by
      rcases hza with h|h
      · exact Or.inl (by omega)
      · exact Or.inr h
    have hzB : z<temporaryB output k m ∨ temporaryB output k m+2*(k*k) ≤ z := by
      rcases hza with h|h
      · left
        have hsep := squares_separate output k m
        omega
      · exact Or.inr (by omega)
    have hzA : z<temporaryA output k m ∨ temporaryA output k m+2*(k*k) ≤ z := by
      rcases hza with h|h
      · exact Or.inl h
      · exact Or.inr (by omega)
    exact (hMemM z hz hzM).trans ((hMemB z hzB).trans (hMemA z hzA))
  · intro i hi
    exact (hIdxM i hi).trans ((hIdxB i hi).trans (hIdxA i hi))
  · intro i hi
    exact (hRealsM i hi).trans ((hRealsB i hi).trans (hRealsA i hi))

end NLAPolynomialMatrixPointProduct
