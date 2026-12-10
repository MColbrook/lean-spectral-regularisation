module

public import SpectralRegularisation.Implementation.PositiveInverseSubtreeFramesWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseRecursive
open Matrix DeterministicSpectralRegularisation
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAPositiveInverseOperations
open NLAPositiveInverseFirstDescent NLAPositiveInverseRecoverChild NLAPositiveInverseSecondDescent
open NLAPositiveInverseOutputAssembly NLAPositiveInverseSubtreeSpec NLAPositiveInverseSubtreeFrames
open NLAPositiveInverseFusedOperations NLAPositiveInverseBlockAlgebra NLAMatrixMemoryRefinement
open NLAFastGramInverseRuntime
open scoped ComplexOrder

theorem internal_outcome {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (level d : ℕ) (hPower : d = 2^level)
    (ih : ∀ (base stack depth : ℕ) (s : MachineState), s.pc = 0 → s.indices 1100 = d →
      s.indices 1200 = base → s.indices 1201 = stack → s.indices 1202 = depth →
      (readMatrix s.memory base d).PosDef → arenaEnd q R base d ≤ stack →
      ∃ ticks final, Outcome scheme level d base stack depth s final ticks)
    (base stack depth : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 1100 = d+d) (hBase : s.indices 1200 = base)
    (hStack : s.indices 1201 = stack) (hDepth : s.indices 1202 = depth)
    (hPositive : (readMatrix s.memory base (d+d)).PosDef)
    (hSpace : arenaEnd q R base (d+d) ≤ stack) :
    ∃ ticks final, Outcome scheme (level+1) (d+d) base stack depth s final ticks := by
  have hd : 1 ≤ d := by rw [hPower];exact Nat.one_le_pow _ _ (by decide)
  have hD : d ≤ d+d := by omega
  have hChildArena : arenaEnd q R (childBase q R base (d+d)) d ≤ arenaEnd q R base (d+d) :=
    child_arena_inside q R base (d+d) d (by omega)
  have hChildSpace : arenaEnd q R (childBase q R base (d+d)) d ≤ stack := hChildArena.trans hSpace
  have hChildInputEnd : childBase q R base (d+d)+2*d*d ≤ arenaEnd q R base (d+d) := by
    have hc := arenaCoefficient_ge q R
    have hm := Nat.mul_le_mul_right ((d+d)*(d+d)) hc
    unfold NLAPositiveInverseLayout.childBase NLAPositiveInverseLayout.arenaEnd
    nlinarith only [hm]
  have hChildOutput : output base (d+d) ≤ output (childBase q R base (d+d)) d := by
    have hb := output_before_child q R base (d+d)
    dsimp only [output,slot] at *
    omega
  let M := readBlock s.memory base (d+d) d 0 0
  let B := readBlock s.memory base (d+d) d 0 1
  let C := readBlock s.memory base (d+d) d 1 0
  let D := readBlock s.memory base (d+d) d 1 1
  obtain ⟨tFirst,first,hFirst,hFirstPc,htFirst,hFirstN,hFirstBase,hFirstCursor,hFirstDepth,hFirstInput,
    hFirstB,hFirstC,hFirstD,hFirstWords,hmFirst,hiFirst,hrFirst⟩ :=
    first_descent scheme (d+d) d base stack depth hd (by omega) hSpace s hpc hN hBase hStack hDepth
  have hFirstPositive : (readMatrix first.memory (childBase q R base (d+d)) d).PosDef := by
    rw [hFirstInput]
    exact first_block_positive s.memory base d hPositive
  obtain ⟨tChild1,child1,hChild1⟩ := ih (childBase q R base (d+d)) (stack+3) (depth+1) first hFirstPc
    hFirstN hFirstBase hFirstCursor hFirstDepth hFirstPositive (by omega)
  let K := readMatrix child1.memory (output (childBase q R base (d+d)) d) d
  have hKM : K*M = 1 := by simpa only [K,M,hFirstInput] using hChild1.inverse
  have hWords1 : ∀ i < 3, child1.memory (stack+i) = ([d+d,0,d].getD i 0 : ℝ) := by
    intro i hi
    exact (hChild1.saved_parent hChildSpace i hi).trans (hFirstWords i hi)
  obtain ⟨tRecover1,recovered1,hRecover1,hRecovered1Pc,htRecover1,hRecovered1,hKRecovered,hmRecover1,hiRecover1,hrRecover1⟩ :=
    recover_child scheme (d+d) d 0 base stack depth (by omega) hD (by decide) child1 hChild1.returned
      hChild1.dimension hChild1.base_eq hChild1.cursor hChild1.depth_eq hChild1.zero hChild1.one hChild1.two hWords1
  simp only [ite_true] at hRecovered1Pc hKRecovered hmRecover1
  have hK1 : readMatrix recovered1.memory (slot base (d+d) 12) d = K := by
    simpa only [K,output,slot] using hKRecovered
  have parent1 (offset : ℕ) (hOffset : offset+2 ≤ 12) :
      readMatrix recovered1.memory (slot base (d+d) offset) d = readMatrix first.memory (slot base (d+d) offset) d := by
    exact (preserve_slot child1.memory recovered1.memory base (d+d) d 12 offset hD (Or.inl hOffset) hmRecover1).trans
      (hChild1.parent_slot hD hSpace offset (by omega))
  have hB1 : readMatrix recovered1.memory (slot base (d+d) 6) d = B := (parent1 6 (by decide)).trans hFirstB
  have hC1 : readMatrix recovered1.memory (slot base (d+d) 8) d = C := (parent1 8 (by decide)).trans hFirstC
  have hD1 : readMatrix recovered1.memory (slot base (d+d) 10) d = D := (parent1 10 (by decide)).trans hFirstD
  obtain ⟨tSecond,second,hSecond,hSecondPc,htSecond,hSecondN,hSecondBase,hSecondCursor,hSecondDepth,hSecondInput,
    hSecondK,hSecondP,hSecondQ,hSecondWords,hmSecond,hiSecond,hrSecond⟩ :=
    second_descent scheme hq (d+d) d base stack depth hd (by omega) hSpace recovered1 hRecovered1Pc hRecovered1
      K B C D hK1 hB1 hC1 hD1
  have hSecondPositive : (readMatrix second.memory (childBase q R base (d+d)) d).PosDef := by
    rw [hSecondInput]
    exact next_block_positive s.memory base d K hPositive hKM
  obtain ⟨tChild2,child2,hChild2⟩ := ih (childBase q R base (d+d)) (stack+3) (depth+1) second hSecondPc
    hSecondN hSecondBase hSecondCursor hSecondDepth hSecondPositive (by omega)
  let T := readMatrix child2.memory (output (childBase q R base (d+d)) d) d
  have hTS : T*(D-(C*K)*B) = 1 := by simpa only [T,hSecondInput] using hChild2.inverse
  have hWords2 : ∀ i < 3, child2.memory (stack+i) = ([d+d,1,d].getD i 0 : ℝ) := by
    intro i hi
    exact (hChild2.saved_parent hChildSpace i hi).trans (hSecondWords i hi)
  obtain ⟨tRecover2,recovered2,hRecover2,hRecovered2Pc,htRecover2,hRecovered2,hTRecovered,hmRecover2,hiRecover2,hrRecover2⟩ :=
    recover_child scheme (d+d) d 1 base stack depth (by omega) hD (by decide) child2 hChild2.returned
      hChild2.dimension hChild2.base_eq hChild2.cursor hChild2.depth_eq hChild2.zero hChild2.one hChild2.two hWords2
  simp only [show ¬(1:ℕ)=0 by decide,ite_false] at hRecovered2Pc hTRecovered hmRecover2
  have hT2 : readMatrix recovered2.memory (slot base (d+d) 20) d = T := by
    simpa only [T,output,slot] using hTRecovered
  have parent2 (offset : ℕ) (hOffset : offset+2 ≤ 20) :
      readMatrix recovered2.memory (slot base (d+d) offset) d = readMatrix second.memory (slot base (d+d) offset) d := by
    exact (preserve_slot child2.memory recovered2.memory base (d+d) d 20 offset hD (Or.inl hOffset) hmRecover2).trans
      (hChild2.parent_slot hD hSpace offset (by omega))
  have hK2 := (parent2 12 (by decide)).trans hSecondK
  have hP2 := (parent2 14 (by decide)).trans hSecondP
  have hQ2 := (parent2 16 (by decide)).trans hSecondQ
  obtain ⟨tTail,final,hTail,hFinalPc,htTail,hFinal,hAssembled,hmTail,hiTail,hrTail⟩ :=
    upper_output_execution scheme hq d 1 base stack depth hd recovered2 hRecovered2Pc hRecovered2 K B C T hK2 hP2 hQ2 hT2
  let total := tFirst+(tChild1+(tRecover1+(tSecond+(tChild2+(tRecover2+tTail)))))
  have he : execute (inverseProgram scheme) total s = some final := by
    dsimp only [total]
    rw [execute_add,hFirst,Option.bind_some,execute_add,hChild1.execution,Option.bind_some,
      execute_add,hRecover1,Option.bind_some,execute_add,hSecond,Option.bind_some,
      execute_add,hChild2.execution,Option.bind_some,execute_add,hRecover2,Option.bind_some]
    exact hTail
  have hClock : total ≤ inverseClock q R 2000 (level+1) := by
    have hc1 := hChild1.clock
    have hc2 := hChild2.clock
    have hOrder : 2^(level+1) = d+d := by rw [pow_succ,←hPower];ring
    rw [inverseClock,←hPower,hOrder]
    dsimp only [total]
    omega
  have hInverse : readMatrix final.memory (output base (d+d)) (d+d)*readMatrix s.memory base (d+d) = 1 :=
    (assembled_memory_inverse s.memory final.memory base (output base (d+d)) d K T hKM hTS hAssembled).1
  refine ⟨total,final,⟨he,hFinalPc,hClock,hFinal.dimension,hFinal.base,hFinal.cursor,hFinal.depth,hFinal.zero,
    hFinal.one,hFinal.two,hInverse,?_,?_,?_⟩⟩
  · intro a ha hs
    have hStackApart : a < stack ∨ stack+3 ≤ a := by omega
    have hFirstApart : a < slot base (d+d) 4 ∨ childBase q R base (d+d)+2*d*d ≤ a := by
      have hl := slot_le base (d+d) 2 4 (by decide)
      change a < slot base (d+d) 2 ∨ _ at ha
      omega
    have hSecondApart : a < slot base (d+d) 14 ∨ childBase q R base (d+d)+2*d*d ≤ a := by
      have hl := slot_le base (d+d) 2 14 (by decide)
      change a < slot base (d+d) 2 ∨ _ at ha
      omega
    have hRecoverApart (target : ℕ) (hLow : 2 ≤ target) (hHigh : target ≤ 26) :
        a < slot base (d+d) target ∨ slot base (d+d) target+2*d*d ≤ a := by
      have hl := slot_le base (d+d) 2 target hLow
      have he := (source_slot_before_product base (d+d) d target hD hHigh).trans
        ((Nat.le_add_right _ _).trans (product_output_before_child q R base (d+d) d hD))
      have hc := child_base_le_arena_end q R base (d+d)
      change a < slot base (d+d) 2 ∨ _ at ha
      omega
    have hTailApart : a < output base (d+d) ∨ childBase q R base (d+d) ≤ a := by
      have hc := child_base_le_arena_end q R base (d+d)
      omega
    exact (hmTail a hTailApart).trans ((hmRecover2 a (hRecoverApart 20 (by decide) (by decide))).trans
      ((hChild2.parent_frame hChildOutput hChildArena a ha hs).trans ((hmSecond a hSecondApart hStackApart).trans
        ((hmRecover1 a (hRecoverApart 12 (by decide) (by decide))).trans
          ((hChild1.parent_frame hChildOutput hChildArena a ha hs).trans (hmFirst a hFirstApart hStackApart))))))
  · intro i hi
    exact (hiTail i (by omega) (by omega)).trans ((hiRecover2 i hi).trans ((hChild2.indices i hi).trans
      ((hiSecond i hi).trans ((hiRecover1 i hi).trans ((hChild1.indices i hi).trans (hiFirst i hi))))))
  · intro i hi
    exact (hrTail i hi).trans ((hrRecover2 i hi).trans ((hChild2.reals i hi).trans
      ((hrSecond i hi).trans ((hrRecover1 i hi).trans ((hChild1.reals i hi).trans (hrFirst i hi))))))

theorem subtree_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (level : ℕ) : ∀ (n : ℕ), n = 2^level → ∀ (base stack depth : ℕ) (s : MachineState),
      s.pc = 0 → s.indices 1100 = n → s.indices 1200 = base → s.indices 1201 = stack → s.indices 1202 = depth →
      (readMatrix s.memory base n).PosDef → arenaEnd q R base n ≤ stack →
      ∃ ticks final, Outcome scheme level n base stack depth s final ticks := by
  induction level with
  | zero =>
    intro n hn base stack depth s hpc hN hBase hStack hDepth hPositive hSpace
    have hn1 : n=1 := by simpa using hn
    subst n
    obtain ⟨final,h⟩ := leaf_outcome scheme base stack depth s hpc hN hBase hStack hDepth hPositive
    exact ⟨23,final,h⟩
  | succ level ih =>
    intro n hn base stack depth s hpc hN hBase hStack hDepth hPositive hSpace
    have hn2 : n = 2^level+2^level := by rw [hn,pow_succ];ring
    rw [hn2] at hN hPositive hSpace ⊢
    exact internal_outcome scheme hq level (2^level) rfl
      (by intro base stack depth s hpc hN hBase hStack hDepth hPositive hSpace
          exact ih _ rfl base stack depth s hpc hN hBase hStack hDepth hPositive hSpace)
      base stack depth s hpc hN hBase hStack hDepth hPositive hSpace

end NLAPositiveInverseRecursive
