module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdSecondCallMetadataWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdRunSpecWork
public import SpectralRegularisation.Implementation.PolynomialBalancedHalfGcdWork

@[expose] public section

/-! Actual Euclidean matrix prefix followed by the second recursive entry
of the SAME root controller. The only table premises are ordinary prior
matrix/quotient and D/remainder words. Retained stage-metadata ABI of the author's frozen proof; code unchanged. No prepared E(Q)R, high parts, frame
or recursive execution is an input. The global induction must prove the
explicit fresh-arena/stack separation below. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdSecondChildRefinement
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdSecondCall
open NLAPolynomialHalfGcdBounds
open NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdLift
open NLAPolynomialHalfGcdProgram
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAPolynomialRemainderTrim (effectiveCount)

attribute [local irreducible] rootProgram address blockLengths
  NLAPolynomialEuclideanMatrix.matrixProgram NLAPolynomialSecondChildEntry.entryProgram

theorem prefix_matrix_second_entry (radix big cut B : ℕ) (hk : 2 ≤ radix) (f g : Polynomial ℂ)
    (hOrder : g.natDegree ≤ f.natDegree) (hLevel : big ≤ f.natDegree) (initial : MachineState) (hpc : initial.pc = address radix 15) :
    let R := partialTransform big f g
    let C := (act R f g).1
    let D := (act R f g).2
    let P := f.natDegree+1
    let W := P+initial.indices 1525
    let stride := (4+67*radix)*W
    let erRel := initial.indices 1601+2+14*W+8*stride
    let stageFrontier := erRel+8*P
    let shift := 2*cut-D.natDegree
    let N := D.natDegree+1-shift
    let M := effectiveCount (C%D)-shift
    (D ≠ 0) → (cut ≤ D.natDegree) →
    initial.indices 1500 = P → initial.indices 1515 = cut → initial.indices 1512 = D.natDegree →
    initial.indices 1514 = D.natDegree+1 → initial.indices 1527 = effectiveCount (C%D) →
    initial.indices 1609 ≤ P →
    (∀ r < 4, (NLAPolynomialMatrixJoin.entry R r).degree < (initial.indices 1609 : WithBot ℕ)) →
    TransformWords initial.memory (initial.indices 1600+initial.indices 1608) (initial.indices 1609) R →
    initial.indices 1608+8*initial.indices 1609 ≤ initial.indices 1601 →
    (C/D).degree < (initial.indices 1525 : WithBot ℕ) →
    initial.indices 1524+2*initial.indices 1525 ≤ initial.indices 1601 →
    (∀ i < initial.indices 1525, readComplex initial.memory (initial.indices 1600+initial.indices 1524) i = (C/D).coeff i) →
    initial.indices 1518+2*(D.natDegree+1) ≤ initial.indices 1601 →
    initial.indices 1526+2*effectiveCount (C%D) ≤ initial.indices 1601 →
    (∀ i < D.natDegree+1, readComplex initial.memory (initial.indices 1600+initial.indices 1518) i = D.coeff i) →
    (∀ i < effectiveCount (C%D), readComplex initial.memory (initial.indices 1600+initial.indices 1526) i = (C%D).coeff i) →
    initial.indices 1600+stageFrontier+2*(N+M) ≤ initial.indices 1605+initial.indices 1590 →
    initial.indices 1600+stageFrontier+2*(N+M)+(10000*(radix+1))*N^2 ≤ initial.indices 1605 →
    stageFrontier+2*(N+M)+(10000*(radix+1))*N^2 ≤ B →
    (∀ i < 31, initial.indices (1500+i) ≤ B) →
    ∃ ticks stage child,
      execute (rootProgram radix) ticks initial = some child ∧ child.pc = 0 ∧
      NLAPolynomialHalfGcdRunSpec.NodeInputs radix B (highPart shift D) (highPart shift (C%D)) child ∧
      (highPart shift D).natDegree < f.natDegree ∧
      (∀ i < 31, NLAPolynomialSecondChildEntry.parentValue stage stageFrontier shift (effectiveCount (C%D))
        (initial.indices 1518) (initial.indices 1526) cut i ≤ B) ∧
      stage.pc = address radix 18 ∧ stage.indices 1522 = erRel ∧ stage.indices 1523 = P ∧ stage.indices 1601 = stageFrontier ∧
      (∀ i < 31, i ≠ 22 → i ≠ 23 → stage.indices (1500+i) = initial.indices (1500+i)) ∧
      TransformWords stage.memory (initial.indices 1600+erRel) P (compose (step (C/D)) R) ∧
      (∀ r < 4, (NLAPolynomialMatrixJoin.entry (compose (step (C/D)) R) r).degree < (P : WithBot ℕ)) ∧
      child.indices 1500 = N ∧ child.indices 1501 = M ∧ child.indices 1502 = stageFrontier ∧
      child.indices 1503 = stageFrontier+2*N ∧ child.indices 1504 = stageFrontier+2*(N+M) ∧
      child.indices 1601 = stageFrontier+2*(N+M) ∧ child.indices 1590 = initial.indices 1590+39 ∧
      child.indices 1600 = initial.indices 1600 ∧ child.indices 1605 = initial.indices 1605 ∧
      highPart shift D ≠ 0 ∧ M ≤ N ∧ (highPart shift (C%D)).natDegree ≤ (highPart shift D).natDegree ∧
      (highPart shift D).degree < (N : WithBot ℕ) ∧ (highPart shift (C%D)).degree < (M : WithBot ℕ) ∧
      (∀ i < N, readComplex child.memory (initial.indices 1600+stageFrontier) i = (highPart shift D).coeff i) ∧
      (∀ i < M, readComplex child.memory (initial.indices 1600+stageFrontier+2*N) i = (highPart shift (C%D)).coeff i) ∧
      (∀ i < 31, child.memory (initial.indices 1605+initial.indices 1590+i) =
        (NLAPolynomialSecondChildEntry.parentValue stage stageFrontier shift (effectiveCount (C%D))
          (initial.indices 1518) (initial.indices 1526) cut i : ℝ)) ∧
      (∀ i < 8, child.memory (initial.indices 1605+initial.indices 1590+31+i) = initial.registers (32+i)) ∧
      TransformWords child.memory (initial.indices 1600+erRel) P (compose (step (C/D)) R) ∧
      (∀ i, 8 ≤ i → child.registers i = stage.registers i) ∧
      (∀ i, 32 ≤ i → child.registers i = initial.registers i) ∧
      (∀ i, 1700 ≤ i → child.indices i = initial.indices i) ∧
      (∀ x, (x < initial.indices 1600+initial.indices 1601 ∨ initial.indices 1600+stageFrontier+2*(N+M) ≤ x) →
        (x < initial.indices 1605+initial.indices 1590 ∨ initial.indices 1605+initial.indices 1590+39 ≤ x) →
        child.memory x = initial.memory x) ∧
      ticks ≤ 8*NLAToomRootExecution.rootClock radix W+151*W+88*(2*W-1)+76*P+11*(N+M)+922 := by
  dsimp only
  let R := partialTransform big f g
  let C := (act R f g).1
  let D := (act R f g).2
  let P := f.natDegree+1
  let W := P+initial.indices 1525
  let stride := (4+67*radix)*W
  let erRel := initial.indices 1601+2+14*W+8*stride
  let stageFrontier := erRel+8*P
  let shift := 2*cut-D.natDegree
  let N := D.natDegree+1-shift
  let M := effectiveCount (C%D)-shift
  intro hD hLower hParent hCut hDegreeD hCountD hCountR hMatrixCount hSupport hMatrix hEnd hQDegree hQEnd hQWords hDBefore hRBefore hDWords hRWords hStack hArenaRoom hEncodedRoom hMetadata
  obtain ⟨ticks,stage,child,all,pcChild,pcStage,ptrM,cntM,frontierM,parentStage,matrixM,supportM,
    nC,mC,dRelC,rRelC,workC,frontC,cursorC,arenaC,stackC,nonzeroC,orderC,natOrderC,degreeDC,degreeRC,
    wordsDC,wordsRC,naturalsC,scalarsC,matrixC,regC,regOld,indexOld,memoryOld,cost⟩ :=
    NLAPolynomialHalfGcdSecondCallMetadata.prefix_matrix_second_entry radix big cut hk f g hOrder initial hpc
      hD hLower hParent hCut hDegreeD hCountD hCountR hMatrixCount hSupport hMatrix hEnd hQDegree hQEnd hQWords
      hDBefore hRBefore hDWords hRWords hStack
  change cut ≤ D.natDegree at hLower
  change initial.indices 1600+stageFrontier+2*(N+M)+(10000*(radix+1))*N^2 ≤ initial.indices 1605 at hArenaRoom
  change stageFrontier+2*(N+M)+(10000*(radix+1))*N^2 ≤ B at hEncodedRoom
  have shiftLe : shift ≤ D.natDegree := by dsimp [shift];omega
  have childCount : (highPart shift D).natDegree+1 = N := by rw [highPart_natDegree];dsimp [N];omega
  have childArena : child.indices 1600 = initial.indices 1600 := arenaC
  have childStack : child.indices 1605 = initial.indices 1605 := stackC
  have frontierChild : child.indices 1601 = stageFrontier+2*(N+M) := frontC
  have nChild : child.indices 1500 = N := nC
  have mChild : child.indices 1501 = M := mC
  have dChild : child.indices 1502 = stageFrontier := dRelC
  have rChild : child.indices 1503 = stageFrontier+2*N := rRelC
  have childInput : NLAPolynomialHalfGcdRunSpec.NodeInputs radix B (highPart shift D) (highPart shift (C%D)) child := by
    refine {
      pc := pcChild
      first_nonzero := nonzeroC
      degree_order := natOrderC
      first_count := nChild.trans childCount.symm
      second_count := ?_
      second_support := ?_
      first_before := ?_
      second_before := ?_
      first_words := ?_
      second_words := ?_
      arena_room := ?_
      encoded_room := ?_ }
    · rw [mChild,childCount];exact orderC
    · rw [mChild];exact degreeRC
    · rw [dChild,frontierChild,childCount];omega
    · rw [rChild,frontierChild,mChild];omega
    · intro i hi
      rw [childArena,dChild]
      exact wordsDC i (by rw [childCount] at hi;exact hi)
    · intro i hi
      rw [childArena,rChild]
      have e := wordsRC i (by rw [mChild] at hi;exact hi)
      change readComplex child.memory (initial.indices 1600+stageFrontier+2*N) i = (highPart shift (C%D)).coeff i at e
      simpa only [Nat.add_assoc] using e
    · rw [childArena,childStack,frontierChild,childCount]
      simpa only [Nat.add_assoc] using hArenaRoom
    · rw [frontierChild,childCount]
      exact hEncodedRoom
  have smaller : (highPart shift D).natDegree < f.natDegree := by
    have dUpper : D.natDegree < big := (NLAPolynomialHalfGcdAlgebra.partialTransform_stops big f g).resolve_left hD
    rw [highPart_natDegree]
    omega
  have stageBound : stageFrontier ≤ B := by omega
  have pBound : P ≤ B := by dsimp [stageFrontier,erRel] at stageBound;omega
  have bTwo : 2 ≤ B := by dsimp [stageFrontier,erRel] at stageBound;omega
  have dParent : D.natDegree ≤ P := by
    have upper : D.natDegree < big := (partialTransform_stops big f g).resolve_left hD
    exact upper.le.trans (hLevel.trans (Nat.le_succ _))
  have cutParent : cut ≤ P := hLower.trans dParent
  have shiftParent : shift ≤ P := shiftLe.trans dParent
  have valueBound (i : ℕ) (hi : i < 31) :
      NLAPolynomialSecondChildEntry.parentValue stage stageFrontier shift (effectiveCount (C%D))
        (initial.indices 1518) (initial.indices 1526) cut i ≤ B := by
    unfold NLAPolynomialSecondChildEntry.parentValue
    split_ifs
    · exact bTwo
    · exact cutParent.trans pBound
    · exact shiftParent.trans pBound
    · exact stageBound
    · exact hMetadata 26 (by decide)
    · exact hMetadata 18 (by decide)
    · rw [←hCountR];exact hMetadata 27 (by decide)
    · by_cases h22 : i = 22
      · subst i
        change stage.indices 1522 ≤ B
        rw [ptrM]
        dsimp [stageFrontier] at stageBound
        omega
      · by_cases h23 : i = 23
        · subst i
          change stage.indices 1523 ≤ B
          rw [cntM]
          exact pBound
        · rw [parentStage i hi h22 h23]
          exact hMetadata i hi
  exact ⟨ticks,stage,child,all,pcChild,childInput,smaller,valueBound,pcStage,ptrM,cntM,frontierM,parentStage,matrixM,supportM,
    nC,mC,dRelC,rRelC,workC,frontC,cursorC,arenaC,stackC,nonzeroC,orderC,natOrderC,degreeDC,degreeRC,
    wordsDC,wordsRC,naturalsC,scalarsC,matrixC,regC,regOld,indexOld,memoryOld,cost⟩

end NLAPolynomialHalfGcdSecondChildRefinement
end
