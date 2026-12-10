module

public import SpectralRegularisation.Implementation.PolynomialMatrixPointProductWork
public import SpectralRegularisation.Implementation.PolynomialMatrixPointAdvanceWork

@[expose] public section

noncomputable section
namespace NLAPolynomialMatrixPointInvariant
open Matrix DeterministicSpectralRegularisation
open NLAPolynomialMatrixPointProgram NLAPolynomialMatrixPointLayout NLAPolynomialMatrixPointData
open NLAPolynomialMatrixPointProduct NLAPolynomialMatrixPointAdvance NLAPolynomialMatrixPointMemory

structure Invariant (q R k m a b output : ℕ) (initial : MachineState)
    (t : ℕ) (s : MachineState) : Prop where
  cached : Cached k m a b output t s
  products : ∀ j<t, NLAMatrixMemoryRefinement.readMatrix s.memory (pointBase output k j) k=
    pointMatrix initial.memory a k m j*pointMatrix initial.memory b k m j
  memoryFrame : ∀ z, (z<output ∨ valuesEnd output k m ≤ z) →
    (z<temporaryA output k m ∨ endAddress q R output k m ≤ z) → s.memory z=initial.memory z
  indexFrame : ∀ i, 9540 ≤ i → s.indices i=initial.indices i
  realFrame : ∀ i, 32 ≤ i → s.registers i=initial.registers i

theorem invariant_pc (q R k m a b output t pc : ℕ) (initial s : MachineState)
    (h : Invariant q R k m a b output initial t s) :
    Invariant q R k m a b output initial t {s with pc:=pc} := by
  rcases h with ⟨hc,hp,hm,hi,hr⟩
  rcases hc with ⟨hk,hm0,hA,hB,ht,ha,hb,ho,hcells,h1,h2,h0,hstride⟩
  exact ⟨⟨hk,hm0,hA,hB,ht,ha,hb,ho,hcells,h1,h2,h0,hstride⟩,hp,hm,hi,hr⟩

theorem body_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (k m a b output t : ℕ) (initial s : MachineState) (hpc : s.pc=address scheme 2)
    (hInv : Invariant q R k m a b output initial t s) (ht : t<m)
    (hA : valuesEnd a k m ≤ output) (hB : valuesEnd b k m ≤ output) :
    ∃ ticks u, execute (pointProgram scheme) ticks s=some u ∧
      ticks ≤ NLAUniformMatrixRoot.rootClock q R k+22*(k*k)+37 ∧
      (pointProgram scheme)[u.pc]?=some (.indexAdd 9507 9507 9512 (address scheme 1)) ∧
      u.indices 9507=t ∧ u.indices 9501=m ∧ u.indices 9512=1 ∧
      Invariant q R k m a b output initial (t+1)
        (countedLoopBump u 9507 9512 (address scheme 1)) := by
  have hTmp : output ≤ temporaryA output k m := by
    dsimp only [temporaryA,valuesEnd]
    omega
  have hInputPrefix (z : ℕ) (hz : z<output) : s.memory z=initial.memory z :=
    hInv.memoryFrame z (Or.inl hz) (Or.inl (by omega))
  have hPointA : pointMatrix s.memory a k m t=pointMatrix initial.memory a k m t :=
    pointMatrix_congr initial.memory s.memory a k m t output ht hA hInputPrefix
  have hPointB : pointMatrix s.memory b k m t=pointMatrix initial.memory b k m t :=
    pointMatrix_congr initial.memory s.memory b k m t output ht hB hInputPrefix
  obtain ⟨tp,product,heProduct,hpcProduct,htp,hcProduct,hProduct,hMemProduct,hIdxProduct,hRealProduct⟩ :=
    point_product_execute scheme hq k m a b output t s hpc hInv.cached ht hA hB
  obtain ⟨u,heAdvance,hAt,htFinal,hmFinal,h1Final,hcFinal,hMemAdvance,hRealAdvance,hIdxAdvance⟩ :=
    advance_execute scheme k m a b output t product hpcProduct hcProduct
  have hExec : execute (pointProgram scheme) (tp+3) s=some u := by
    rw [execute_add,heProduct,Option.bind_some]
    exact heAdvance
  refine ⟨tp+3,u,hExec,by omega,hAt,htFinal,hmFinal,h1Final,hcFinal,?_,?_,?_,?_⟩
  · intro j hj
    change NLAMatrixMemoryRefinement.readMatrix u.memory (pointBase output k j) k=_
    rw [hMemAdvance]
    by_cases h : j<t
    · have hKept : NLAMatrixMemoryRefinement.readMatrix product.memory (pointBase output k j) k=
          NLAMatrixMemoryRefinement.readMatrix s.memory (pointBase output k j) k := by
        apply readMatrix_congr s.memory product.memory (pointBase output k j) k
        intro z hz0 hz1
        have hBefore := point_before_next output k j t h
        have hEnd := point_output_before_temporary output k m t ht
        exact hMemProduct z (Or.inl (by omega)) (Or.inl (by omega))
      exact hKept.trans (hInv.products j h)
    · have heq : j=t := by omega
      subst j
      rw [hProduct,hPointA,hPointB]
  · intro z hzo hza
    change u.memory z=initial.memory z
    have hzPoint : z<pointBase output k t ∨ pointBase output k t+2*k*k ≤ z := by
      rcases hzo with h|h
      · left
        dsimp only [pointBase]
        omega
      · right
        have hEnd := point_before_output_end output k m t ht
        omega
    exact (congrFun hMemAdvance z).trans
      ((hMemProduct z hzPoint hza).trans (hInv.memoryFrame z hzo hza))
  · intro i hi
    change (Function.update u.indices 9507 (u.indices 9507+u.indices 9512)) i=initial.indices i
    rw [Function.update_of_ne (by omega : i≠9507)]
    exact (hIdxAdvance i hi).trans ((hIdxProduct i hi).trans (hInv.indexFrame i hi))
  · intro i hi
    change u.registers i=initial.registers i
    exact (congrFun hRealAdvance i).trans ((hRealProduct i hi).trans (hInv.realFrame i hi))

end NLAPolynomialMatrixPointInvariant
