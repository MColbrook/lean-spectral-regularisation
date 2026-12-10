module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdCompletedReturnScratchWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdScanCachesWork

@[expose] public section

/-! The continuing first return of the SAME controller. The canonical child
matrix is returned through the actual saved frame, padding, four concrete
products, scalar lift and coefficient decision. This local theorem still
expects the completed child invariant and the real saved-frame words; the
whole-node induction must derive them from its smaller actual child run. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
namespace NLAPolynomialHalfGcdContinueReturn
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdLift NLAPolynomialHalfGcdBounds NLAPolynomialHalfGcdLeading
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdNodeSpec
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

attribute [local irreducible] rootProgram address blockLengths

theorem first_continue_return (radix M B : ℕ) (hk : 2 ≤ radix)
    (f g : Polynomial ℂ) (hf : f ≠ 0) (hNonconstant : 0 < f.natDegree)
    (hOrder : g.natDegree ≤ f.natDegree) (hM : M ≤ f.natDegree+1)
    (hgDegree : g.degree < (M : WithBot ℕ))
    (childInitial current : MachineState)
    (child : Completed radix (highPart ((f.natDegree+1)/2) f) (highPart ((f.natDegree+1)/2) g) childInitial current)
    (values : List ℕ) (scalars : ℕ → ℝ) (hLength : values.length = 31) (hBound : ∀ q ∈ values, q ≤ B)
    (hParent : values.getD 0 0 = f.natDegree+1) (hSecond : values.getD 1 0 = M)
    (hStage : values.getD 6 0 = 1) (hShift : values.getD 15 0 = (f.natDegree+1)/2)
    (hDegree : values.getD 10 0 = f.natDegree)
    (hAlpha : Complex.mk (scalars 2) (scalars 3) = f.leadingCoeff)
    (hWeightOne : Complex.mk (scalars 0) (scalars 1) = 1) (hCursor : 39 ≤ current.indices 1590)
    (hNaturals : ∀ i < 31, current.memory (current.indices 1605+(current.indices 1590-39)+i) = (values.getD i 0 : ℝ))
    (hScalars : ∀ i < 8, current.memory (current.indices 1605+current.indices 1590-8+i) = scalars i)
    (hFBefore : values.getD 2 0+2*(f.natDegree+1) ≤ current.indices 1601)
    (hGBefore : values.getD 3 0+2*M ≤ current.indices 1601)
    (hFWords : ∀ i < f.natDegree+1, readComplex current.memory (current.indices 1600+values.getD 2 0) i = f.coeff i)
    (hGWords : ∀ i < M, readComplex current.memory (current.indices 1600+values.getD 3 0) i = g.coeff i) :
    let P := f.natDegree+1
    let m := P/2
    let c := (f.natDegree-m+1)/2
    let R := partialTransform (m+c) f g
    let C := (act R f g).1
    let D := (act R f g).2
    let finish := current.indices 1601+12*P+4*((4+67*radix)*P)
    ¬(D = 0 ∨ D.natDegree < m) →
    ∃ ticks final, execute (rootProgram radix) ticks current = some final ∧
      final.pc = address radix 12 ∧ final.indices 1601 = finish ∧
      final.indices 1600 = current.indices 1600 ∧ final.indices 1605 = current.indices 1605 ∧
      final.indices 1590 = current.indices 1590-39 ∧
      final.indices 1500 = P ∧ final.indices 1501 = M ∧ final.indices 1515 = m ∧
      final.indices 1517 = current.indices 1601+12*P ∧
      final.indices 1518 = current.indices 1601+12*P+2*((4+67*radix)*P) ∧
      final.indices 1519 = 2*P-1 ∧
      final.indices 1511 = C.natDegree ∧ final.indices 1512 = D.natDegree ∧
      final.indices 1513 = C.natDegree+1 ∧ final.indices 1514 = D.natDegree+1 ∧
      final.indices 1130 = C.natDegree ∧ final.indices 1131 = D.natDegree ∧
      final.indices 1608 = current.indices 1608 ∧ final.indices 1609 = current.indices 1609 ∧
      final.indices 1621 = current.indices 1621 ∧ final.indices 1621 ≤ 1 ∧
      final.indices 1516 ≤ 1 ∧ final.indices 1520 = 1 ∧ final.indices 1521 = 1 ∧
      (∀ i < 31, i ≠ 11 → i ≠ 12 → i ≠ 13 → i ≠ 14 → i ≠ 16 →
        i ≠ 17 → i ≠ 18 → i ≠ 19 → i ≠ 20 → i ≠ 21 → final.indices (1500+i) = values.getD i 0) ∧
      word final 32 33 = NLAPolynomialResultantPrefix.prefixWeight (m+c) f g ∧
      word final 36 37 = C.leadingCoeff ∧ word final 38 39 = D.leadingCoeff ∧
      (∀ i < 2*P-1, readComplex final.memory (final.indices 1600+final.indices 1517) i = C.coeff i) ∧
      (∀ i < 2*P-1, readComplex final.memory (final.indices 1600+final.indices 1518) i = D.coeff i) ∧
      TransformWords final.memory (final.indices 1600+final.indices 1608) (final.indices 1609) R ∧
      (∀ r < 4, (NLAPolynomialMatrixJoin.entry R r).degree < (final.indices 1609 : WithBot ℕ)) ∧
      (∀ x, x < current.indices 1600+current.indices 1601 ∨ current.indices 1600+finish ≤ x → final.memory x = current.memory x) ∧
      (∀ i, 1630 ≤ i → final.indices i = current.indices i) ∧
      (∀ i, 40 ≤ i → final.registers i = current.registers i) ∧
      ticks ≤ 4*NLAToomRootExecution.rootClock radix P+44*(2*P-1)+114*P+341*Nat.clog 2 (B+1)+
        NLAPolynomialResultantLiftFactorMachine.liftClock m (f.natDegree-m) (current.indices 1620)+24*(2*P-1)+861 := by
  dsimp only
  let P := f.natDegree+1
  let m := P/2
  let c := (f.natDegree-m+1)/2
  let R := partialTransform (m+c) f g
  let C := (act R f g).1
  let D := (act R f g).2
  let outRel := current.indices 1601+12*P
  let stride := (4+67*radix)*P
  intro hContinue
  change ¬(D = 0 ∨ D.natDegree < m) at hContinue
  have hD : D ≠ 0 := by intro h;exact hContinue (Or.inl h)
  have hm : m ≤ f.natDegree := by dsimp [m,P];omega
  have hfDegree : f.degree < (P : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast (by dsimp [P];omega : f.natDegree < P))
  obtain ⟨tr,z,er,pcZ,frontZ,cZ,dZ,countZ,oneZ,cursorZ,wordsCZ,wordsDZ,weightZ,parentZ,scalarsZ,memZ,metaZ,regZ,costZ⟩ :=
    NLAPolynomialHalfGcdCompletedReturnScratch.completed_high_return radix P M m B hk (by dsimp [P];omega) false f g hf hOrder hm
      le_rfl hM hfDegree hgDegree childInitial current child values scalars hLength hBound hParent hSecond
      hStage hShift hDegree hAlpha hCursor hNaturals hScalars hFBefore hGBefore hFWords hGWords
  have old (i : ℕ) (hi : 1600 ≤ i) (h1 : i ≠ 1601) (h6 : i ≠ 1606) (h7 : i ≠ 1607)
      (h22 : i ≠ 1622) (h23 : i ≠ 1623) (h24 : i ≠ 1624) : z.indices i = current.indices i := metaZ i hi h1 h6 h7 h22 h23 h24
  have arenaZ : z.indices 1600 = current.indices 1600 := old 1600 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have stackZ : z.indices 1605 = current.indices 1605 := old 1605 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ptrZ : z.indices 1608 = current.indices 1608 := old 1608 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have lenZ : z.indices 1609 = current.indices 1609 := old 1609 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have parityZ : z.indices 1621 = current.indices 1621 := old 1621 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have degreeC : C.degree < ((2*P-1 : ℕ) : WithBot ℕ) := degree_le_natDegree.trans_lt (by
    have b : C.natDegree ≤ f.natDegree := partial_first_natDegree_le (m+c) f g hOrder
    have hp : f.natDegree < 2*P-1 := by dsimp [P];omega
    exact_mod_cast b.trans_lt hp)
  have degreeD : D.degree < ((2*P-1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hD]
    have h : D.natDegree < m+c := (partialTransform_stops (m+c) f g).resolve_left hD
    have hc : m+c ≤ f.natDegree := by dsimp [m,c,P];omega
    have hp : f.natDegree < 2*P-1 := by dsimp [P];omega
    exact_mod_cast (h.trans_le hc).trans hp
  have cutZ : z.indices 1515 = m := (parentZ 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hShift
  obtain ⟨td,final,ed,pcF,cacheCF,cacheDF,degreeCF,degreeDF,countCF,countDF,boundCF,boundDF,flagF,copyF,copyBoundF,zeroF,
    leadingCF,leadingDF,weightF,memF,metaF,regF,costF⟩ :=
    NLAPolynomialHalfGcdScanCaches.first_decision_with_caches radix (2*P-1) (current.indices 1600) outRel (outRel+2*stride) m C D
      (partial_first_ne_zero (m+c) f g hf) degreeC degreeD z pcZ countZ arenaZ cZ dZ cutZ
      (by rw [parityZ];exact child.parity_bound) wordsCZ (by
        intro i hi
        simpa only [outRel,stride,Nat.add_assoc] using wordsDZ i hi)
  have frame (i : ℕ) (hi : 1500 ≤ i) (h11 : i ≠ 1511) (h12 : i ≠ 1512) (h13 : i ≠ 1513)
      (h14 : i ≠ 1514) (h16 : i ≠ 1516) (h21 : i ≠ 1521) (h40 : i ≠ 1540) (h41 : i ≠ 1541) (h50 : i ≠ 1550) :
      final.indices i = z.indices i := metaF i hi h11 h12 h13 h14 h16 h21 h40 h41 h50
  have large (i : ℕ) (hi : 1600 ≤ i) (h1 : i ≠ 1601) (h6 : i ≠ 1606) (h7 : i ≠ 1607)
      (h22 : i ≠ 1622) (h23 : i ≠ 1623) (h24 : i ≠ 1624) : final.indices i = current.indices i :=
    (frame i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (old i hi h1 h6 h7 h22 h23 h24)
  have arenaF : final.indices 1600 = current.indices 1600 := large 1600 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ptrF : final.indices 1608 = current.indices 1608 := large 1608 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have lenF : final.indices 1609 = current.indices 1609 := large 1609 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have highEq : partialTransform (((highPart m f).natDegree+1)/2) (highPart m f) (highPart m g) = R := by
    simpa only [highPart_natDegree] using
      (NLAPolynomialHalfGcdChildSemantics.completed_high_child_fields radix m f g hf hm hOrder childInitial current child).1
  have originalWords : TransformWords current.memory (current.indices 1600+current.indices 1608) (current.indices 1609) R := by
    rw [←highEq,child.arena]
    exact child.matrix_words
  have matrixWords : TransformWords final.memory (final.indices 1600+final.indices 1608) (final.indices 1609) R := by
    rw [arenaF,ptrF,lenF,memF]
    obtain ⟨wa,wb,wc,wd⟩ := originalWords
    have keep (base : ℕ) (he : base+2*current.indices 1609 ≤ current.indices 1600+current.indices 1601) (i : ℕ) (hi : i < current.indices 1609) :
        readComplex z.memory base i = readComplex current.memory base i :=
      NLAPolynomialEuclideanMatrix.readComplex_before current.memory z.memory base _ _ i hi he (fun x hx => memZ x (Or.inl hx))
    have ends := child.matrix_before_frontier
    refine ⟨?_,?_,?_,?_⟩ <;> intro i hi
    · exact (keep _ (by omega) i hi).trans (wa i hi)
    · exact (keep _ (by omega) i hi).trans (wb i hi)
    · exact (keep _ (by omega) i hi).trans (wc i hi)
    · exact (keep _ (by omega) i hi).trans (wd i hi)
  have whole := NLAScalarTrialSelector.execute_trans _ tr td current z final er ed
  refine ⟨tr+td,final,whole,?_,?_,arenaF,?_,?_,?_,?_,?_,?_,?_,?_,degreeCF,degreeDF,countCF,?_,cacheCF,cacheDF,
    ptrF,lenF,?_,?_,copyBoundF,?_,?_,?_,?_,leadingCF,leadingDF,?_,?_,matrixWords,?_,?_,?_,?_,?_⟩
  · simpa only [hContinue,ite_false] using pcF
  · exact (frame 1601 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans frontZ
  · exact large 1605 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact (frame 1590 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cursorZ
  · exact (frame 1500 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((parentZ 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hParent)
  · exact (frame 1501 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((parentZ 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSecond)
  · exact (frame 1515 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cutZ
  · exact (frame 1517 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cZ
  · exact (frame 1518 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans dZ
  · exact (frame 1519 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans countZ
  · simpa only [hD,ite_false] using countDF
  · exact large 1621 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [large 1621 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact child.parity_bound
  · exact (frame 1520 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans oneZ
  · simpa only [hContinue,ite_false] using flagF
  · intro i hi h11 h12 h13 h14 h16 h17 h18 h19 h20 h21
    exact (frame (1500+i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (parentZ i hi h17 h18 h19 h20)
  · rw [weightF,weightZ,hWeightOne,one_mul]
  · intro i hi
    rw [arenaF,memF,frame 1517 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),cZ]
    exact wordsCZ i hi
  · intro i hi
    rw [arenaF,memF,frame 1518 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),dZ]
    simpa only [Nat.add_assoc] using wordsDZ i hi
  · change ∀ r < 4, (NLAPolynomialMatrixJoin.entry R r).degree < (final.indices 1609 : WithBot ℕ)
    rw [lenF,←highEq]
    exact child.matrix_support
  · intro x hx
    rw [memF]
    exact memZ x (by simpa only [Nat.add_assoc] using hx)
  · intro i hi
    exact large i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro i hi
    exact (regF i hi).trans (regZ i hi)
  · change tr+td ≤ 4*NLAToomRootExecution.rootClock radix P+44*(2*P-1)+114*P+341*Nat.clog 2 (B+1)+
      NLAPolynomialResultantLiftFactorMachine.liftClock m (f.natDegree-m) (current.indices 1620)+24*(2*P-1)+861
    change tr ≤ 4*NLAToomRootExecution.rootClock radix P+44*(2*P-1)+114*P+341*Nat.clog 2 (B+1)+
      NLAPolynomialResultantLiftFactorMachine.liftClock m (f.natDegree-m) (current.indices 1620)+805 at costZ
    change td ≤ 24*(2*P-1)+56 at costF
    omega

end NLAPolynomialHalfGcdContinueReturn
end
