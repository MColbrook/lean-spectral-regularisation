module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdSecondSemanticsWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdCompletedReturnWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdJoinCompletionWork

@[expose] public section

/-! Actual second return, scan, matrix join and payload in the SAME controller.
The canonical second child and stored E(Q)R/frame are explicit invariants to
be supplied by the preceding actual child run and protected parent data.
No returned pair, joined matrix or execution trace is an input. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
namespace NLAPolynomialHalfGcdSecondReturnCompletion
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdNodeSpec
open NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdBounds NLAPolynomialHalfGcdLeading NLAPolynomialHalfGcdLift
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

attribute [local irreducible] rootProgram address blockLengths NLAPolynomialHalfGcdBranch.branchProgram

theorem second_return_completed (radix big M B : ℕ) (hk : 2 ≤ radix)
    (f g : Polynomial ℂ) (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree)
    (hBig : (f.natDegree+1)/2 ≤ big) (hTwice : big ≤ 2*((f.natDegree+1)/2)) (hLevel : big ≤ f.natDegree)
    (hContinue : ¬((act (partialTransform big f g) f g).2 = 0 ∨
      (act (partialTransform big f g) f g).2.natDegree < (f.natDegree+1)/2))
    (parentInitial childInitial current : MachineState) :
    let P := f.natDegree+1
    let m := P/2
    let R := partialTransform big f g
    let C := (act R f g).1
    let D := (act R f g).2
    let shift := 2*m-D.natDegree
    let E := compose (step (C/D)) R
    Completed radix (highPart shift D) (highPart shift (C%D)) childInitial current →
    (values : List ℕ) → (scalars : ℕ → ℝ) → values.length = 31 → (∀ q ∈ values, q ≤ B) →
    values.getD 0 0 = P → values.getD 1 0 = M → values.getD 6 0 = 2 → values.getD 15 0 = m →
    values.getD 28 0 = shift → values.getD 12 0 = D.natDegree →
    Complex.mk (scalars 6) (scalars 7) = D.leadingCoeff →
    Complex.mk (scalars 0) (scalars 1) = NLAPolynomialResultantPrefix.prefixWeight big f g*
      ((-1)^(C.natDegree*D.natDegree)*D.leadingCoeff^C.natDegree/C.leadingCoeff^D.natDegree) →
    M ≤ P → (C%D).degree < (M : WithBot ℕ) →
    current.indices 1600 = parentInitial.indices 1600 → current.indices 1590 = parentInitial.indices 1590+39 →
    current.indices 1605 = parentInitial.indices 1605 → parentInitial.indices 1601 ≤ current.indices 1601 →
    (∀ i < 31, current.memory (current.indices 1605+(current.indices 1590-39)+i) = (values.getD i 0 : ℝ)) →
    (∀ i < 8, current.memory (current.indices 1605+current.indices 1590-8+i) = scalars i) →
    values.getD 2 0+2*P ≤ current.indices 1601 → values.getD 3 0+2*M ≤ current.indices 1601 →
    (∀ i < P, readComplex current.memory (current.indices 1600+values.getD 2 0) i = D.coeff i) →
    (∀ i < M, readComplex current.memory (current.indices 1600+values.getD 3 0) i = (C%D).coeff i) →
    values.getD 23 0 = P → values.getD 22 0+8*P ≤ current.indices 1601 →
    TransformWords current.memory (current.indices 1600+values.getD 22 0) P E →
    (∀ r < 4, (NLAPolynomialMatrixJoin.entry E r).degree < (P : WithBot ℕ)) →
    values.getD 16 0 ≤ 1 → determinant E = Polynomial.C ((-1:ℂ)^(values.getD 16 0)) →
    ∃ ticks final, execute (rootProgram radix) ticks current = some final ∧ Completed radix f g parentInitial final ∧
      final.indices 1601 = current.indices 1601+36*P+12*((4+67*radix)*P) ∧
      (∀ x, x < current.indices 1600+current.indices 1601 ∨ current.indices 1600+final.indices 1601 ≤ x → final.memory x = current.memory x) ∧
      (∀ i, 1700 ≤ i → final.indices i = current.indices i) ∧
      (∀ i, 54 ≤ i → final.registers i = current.registers i) ∧
      ticks ≤ 12*NLAToomRootExecution.rootClock radix P+156*(2*P-1)+342*P+341*Nat.clog 2 (B+1)+
        NLAPolynomialResultantLiftFactorMachine.liftClock shift (D.natDegree-shift) (current.indices 1620)+1535 := by
  dsimp only
  let P := f.natDegree+1
  let m := P/2
  let R := partialTransform big f g
  let C := (act R f g).1
  let D := (act R f g).2
  let shift := 2*m-D.natDegree
  let cut := (D.natDegree-shift+1)/2
  let S := partialTransform cut (highPart shift D) (highPart shift (C%D))
  let E := compose (step (C/D)) R
  let stride := (4+67*radix)*P
  intro child values scalars hLength hBound hParent hSecond hStage hCut hShift hDegree hAlpha hWeight hM hRemDegree
    hArena hCursor hStack hFrontier hNaturals hScalars hFBefore hGBefore hFWords hGWords hERCount hEREnd hERWords hERSupport hParityE hDetE
  change ¬(D = 0 ∨ D.natDegree < m) at hContinue
  have hD : D ≠ 0 := by intro h;exact hContinue (Or.inl h)
  have dLower : m ≤ D.natDegree := by by_contra h;exact hContinue (Or.inr (by omega))
  have dUpper : D.natDegree < big := (partialTransform_stops big f g).resolve_left hD
  have shiftLe : shift ≤ D.natDegree := by dsimp [shift,m] at *;omega
  have cutEq : shift+cut = m := by dsimp [shift,cut];omega
  have dSize : D.natDegree+1 ≤ P := by dsimp [P];omega
  have dDegree : D.degree < (P : WithBot ℕ) := by rw [degree_eq_natDegree hD];exact_mod_cast (by omega : D.natDegree<P)
  obtain ⟨sEq,composeEq,_,_,_,_,sCount⟩ :=
    NLAPolynomialHalfGcdSecondSemantics.completed_second_fields radix m big f g hBig hTwice hLevel hContinue childInitial current child
  change S = partialTransform m D (C%D) at sEq
  change compose S E = partialTransform m f g at composeEq
  have fullAct : act S D (C%D) = act (partialTransform m f g) f g := by
    rw [←composeEq,act_compose,act_compose,act_division_step]
  obtain ⟨_,_,weightEq⟩ := NLAPolynomialHalfGcdSecondSemantics.continue_reference m big hBig f g hContinue
  have supportD : (C%D).natDegree ≤ D.natDegree := remainder_natDegree_le_divisor C D hD
  obtain ⟨tr,z,er,pcZ,frontZ,cZ,dZ,countZ,cursorZ,wordsCZ,wordsDZ,weightZ,parentZ,scalarsZ,memZ,metaZ,regZ,costZ⟩ :=
    NLAPolynomialHalfGcdCompletedReturn.completed_high_return radix P M shift B hk (by dsimp [P];omega) true D (C%D) hD supportD shiftLe
      dSize hM dDegree hRemDegree childInitial current child values scalars hLength hBound hParent hSecond hStage hShift hDegree hAlpha
      (by omega) hNaturals hScalars hFBefore hGBefore hFWords hGWords
  have oldZ (i : ℕ) (hi : 1600 ≤ i) (h1 : i ≠ 1601) (h6 : i ≠ 1606) (h7 : i ≠ 1607)
      (h22 : i ≠ 1622) (h23 : i ≠ 1623) (h24 : i ≠ 1624) : z.indices i = current.indices i := metaZ i hi h1 h6 h7 h22 h23 h24
  have arenaZ : z.indices 1600 = current.indices 1600 := oldZ 1600 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have cursor : z.indices 1590 = parentInitial.indices 1590 := by rw [cursorZ,hCursor];omega
  have stackZ : z.indices 1605 = parentInitial.indices 1605 := (oldZ 1605 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hStack
  have srcFirst : partialTransform (shift+(D.natDegree-shift+1)/2) D (C%D) = S := by
    change partialTransform (shift+cut) D (C%D) = S
    rw [cutEq]
    exact sEq.symm
  have pairEq : act (partialTransform (shift+(D.natDegree-shift+1)/2) D (C%D)) D (C%D) = act (partialTransform m f g) f g := by rw [srcFirst];exact fullAct
  have Cnonzero : (act (partialTransform m f g) f g).1 ≠ 0 := partial_first_ne_zero m f g hf
  have degreeC : (act (partialTransform m f g) f g).1.degree < ((2*P-1 : ℕ) : WithBot ℕ) := degree_le_natDegree.trans_lt (by
    have h:=partial_first_natDegree_le m f g hOrder
    have hP : f.natDegree < 2*P-1 := by dsimp [P];omega
    exact_mod_cast h.trans_lt hP)
  have degreeD : (act (partialTransform m f g) f g).2.degree < ((2*P-1 : ℕ) : WithBot ℕ) := by
    by_cases hz : (act (partialTransform m f g) f g).2 = 0
    · simp [hz]
    · rw [degree_eq_natDegree hz]
      have h := (partialTransform_stops m f g).resolve_left hz
      have hmP : m ≤ 2*P-1 := by dsimp [m,P];omega
      exact_mod_cast h.trans_le hmP
  obtain ⟨ts,v,es,ss,pcV,degreeCV,degreeDV,countCV,countDV,boundCV,boundDV,flagV,leadingC,leadingD,cacheCV,cacheDV,memV,metaV,regV,costV⟩ :=
    NLAPolynomialHalfGcdBranch.branchProgram_correct (2*P-1) (current.indices 1600)
      (current.indices 1601+12*P) (current.indices 1601+12*P+2*stride) m
      (act (partialTransform m f g) f g).1 (act (partialTransform m f g) f g).2 Cnonzero degreeC degreeD
      {z with pc := 0} rfl countZ arenaZ cZ dZ
      ((parentZ 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCut)
      (by intro i hi;rw [pairEq] at wordsCZ;exact wordsCZ i hi)
      (by intro i hi;rw [pairEq] at wordsDZ;simpa only [stride,Nat.add_assoc] using wordsDZ i hi)
  let ready := callResult radix 17 19 v
  have scan := execute_call radix 17 19 NLAPolynomialHalfGcdBranch.branchProgram (by decide) rfl z v pcZ ts es ss
  have frame (i : ℕ) (hi : 1500 ≤ i) (h11 : i ≠ 1511) (h12 : i ≠ 1512) (h13 : i ≠ 1513)
      (h14 : i ≠ 1514) (h21 : i ≠ 1521) (h40 : i ≠ 1540) (h41 : i ≠ 1541) : ready.indices i = z.indices i := metaV i hi h11 h12 h13 h14 h21 h40 h41
  have old (i : ℕ) (hi : 1600 ≤ i) (h1 : i ≠ 1601) (h6 : i ≠ 1606) (h7 : i ≠ 1607)
      (h22 : i ≠ 1622) (h23 : i ≠ 1623) (h24 : i ≠ 1624) : ready.indices i = current.indices i :=
    (frame i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (oldZ i hi h1 h6 h7 h22 h23 h24)
  have ptr : ready.indices 1608 = current.indices 1608 := old 1608 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have len : ready.indices 1609 = current.indices 1609 := old 1609 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have arena : ready.indices 1600 = current.indices 1600 := old 1600 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have frontier : ready.indices 1601 = current.indices 1601+12*P+4*stride :=
    (frame 1601 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans frontZ
  have parent (i : ℕ) (hi : i < 31) (h11 : i ≠ 11) (h12 : i ≠ 12) (h13 : i ≠ 13) (h14 : i ≠ 14)
      (h17 : i ≠ 17) (h18 : i ≠ 18) (h19 : i ≠ 19) (h20 : i ≠ 20) (h21 : i ≠ 21) : ready.indices (1500+i) = values.getD i 0 :=
    (frame (1500+i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (parentZ i hi h17 h18 h19 h20)
  have wordFrame : word ready 32 33 = word z 32 33 := by
    apply Complex.ext
    · exact regV 32 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact regV 33 (by decide) (by decide) (by decide) (by decide) (by decide)
  have weight : word ready 32 33 = NLAPolynomialResultantPrefix.prefixWeight m f g := by
    rw [wordFrame,weightZ,hWeight,cutEq]
    exact weightEq
  have memory (x : ℕ) (hx : x < current.indices 1600+current.indices 1601) : ready.memory x = current.memory x := by
    change v.memory x = current.memory x
    rw [memV]
    exact memZ x (Or.inl hx)
  have matrixS : TransformWords ready.memory (ready.indices 1600+ready.indices 1608) (ready.indices 1609) S := by
    rw [arena,ptr,len]
    have childWords : TransformWords current.memory (current.indices 1600+current.indices 1608) (current.indices 1609) S := by
      simpa only [S,cut,highPart_natDegree,child.arena] using child.matrix_words
    obtain ⟨wa,wb,wc,wd⟩ := childWords
    have keep (base i : ℕ) (hi : i < current.indices 1609) (hEnd : base+2*current.indices 1609 ≤ current.indices 1600+current.indices 1601) :=
      NLAPolynomialEuclideanMatrix.readComplex_before current.memory ready.memory base _ _ i hi hEnd memory
    have hEnd := child.matrix_before_frontier
    refine ⟨?_,?_,?_,?_⟩ <;> intro i hi
    · exact (keep _ i hi (by omega)).trans (wa i hi)
    · exact (keep _ i hi (by omega)).trans (wb i hi)
    · exact (keep _ i hi (by omega)).trans (wc i hi)
    · exact (keep _ i hi (by omega)).trans (wd i hi)
  have erPtr : ready.indices 1522 = values.getD 22 0 := parent 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have erLen : ready.indices 1523 = P := (parent 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hERCount
  have matrixE : TransformWords ready.memory (ready.indices 1600+ready.indices 1522) (ready.indices 1523) E := by
    rw [arena,erPtr,erLen]
    obtain ⟨wa,wb,wc,wd⟩ := hERWords
    have keep (base i : ℕ) (hi : i < P) (hEnd : base+2*P ≤ current.indices 1600+current.indices 1601) :=
      NLAPolynomialEuclideanMatrix.readComplex_before current.memory ready.memory base _ _ i hi hEnd memory
    refine ⟨?_,?_,?_,?_⟩ <;> intro i hi
    · exact (keep _ i hi (by omega)).trans (wa i hi)
    · exact (keep _ i hi (by omega)).trans (wb i hi)
    · exact (keep _ i hi (by omega)).trans (wc i hi)
    · exact (keep _ i hi (by omega)).trans (wd i hi)
  have parity : ready.indices 1621 = current.indices 1621 := old 1621 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have erParity : ready.indices 1516 = values.getD 16 0 := parent 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨tj,final,ej,completed,ptrJ,countJ,frontJ,memJ,metaJ,regJ,costJ⟩ :=
    NLAPolynomialHalfGcdJoinCompletion.join_parity_completed radix hk f g hOrder S E composeEq parentInitial ready rfl
      ((parent 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hParent)
      (arena.trans hArena)
      ((frame 1590 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cursor)
      ((frame 1605 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stackZ)
      (by rw [frontier];omega) (by rw [len];exact sCount) (by rw [erLen])
      (by rw [len];simpa only [S,cut,highPart_natDegree] using child.matrix_support) (by rw [erLen];exact hERSupport)
      (by rw [ptr,len,frontier];have h:=child.matrix_before_frontier;omega) (by rw [erPtr,erLen,frontier];omega)
      matrixS matrixE degreeCV cacheCV weight (by rw [erParity];exact hParityE) (by rw [parity];exact child.parity_bound)
      (by rw [parity];simpa only [S,cut,highPart_natDegree] using child.determinant.trans (congrArg Polynomial.C child.determinant_sign))
      (by rw [erParity];exact hDetE)
  have first := NLAScalarTrialSelector.execute_trans _ tr (ts+1) current z ready er scan
  have all := NLAScalarTrialSelector.execute_trans _ (tr+(ts+1)) tj current ready final first ej
  refine ⟨tr+(ts+1)+tj,final,all,completed,?_,?_,?_,?_,?_⟩
  · rw [frontJ,frontier]
    dsimp [P,stride]
    omega
  · intro x hx
    rw [memJ x (by rw [arena,frontier];omega)]
    change v.memory x = current.memory x
    rw [memV]
    exact memZ x (by simpa only [Nat.add_assoc] using (show x < current.indices 1600+current.indices 1601 ∨
      current.indices 1600+(current.indices 1601+12*P)+4*stride ≤ x from by rw [frontJ,frontier] at hx;omega))
  · intro i hi
    exact (metaJ i hi).trans (old i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · intro i hi
    exact (regJ i hi).trans ((regV i (by omega) (by omega) (by omega) (by omega) (by omega)).trans (regZ i (by omega)))
  · change tr+(ts+1)+tj ≤ 12*NLAToomRootExecution.rootClock radix P+156*(2*P-1)+342*P+341*Nat.clog 2 (B+1)+
      NLAPolynomialResultantLiftFactorMachine.liftClock shift (D.natDegree-shift) (current.indices 1620)+1535
    change tr ≤ 4*NLAToomRootExecution.rootClock radix P+44*(2*P-1)+114*P+341*Nat.clog 2 (B+1)+
      NLAPolynomialResultantLiftFactorMachine.liftClock shift (D.natDegree-shift) (current.indices 1620)+805 at costZ
    change ts ≤ 24*(2*P-1)+51 at costV
    change tj ≤ 8*NLAToomRootExecution.rootClock radix P+228*P+88*(2*P-1)+678 at costJ
    omega

end NLAPolynomialHalfGcdSecondReturnCompletion
end
