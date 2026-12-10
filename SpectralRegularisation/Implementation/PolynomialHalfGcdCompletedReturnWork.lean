module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdChildSemanticsWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdReturnStageWork

@[expose] public section

/-! Refinement from the actual completed child's canonical matrix tables to
the six ordinary tables consumed by the fixed controller's return routine.
The saved parent frame and protected parent input arrays remain explicit
invariants for the global execution induction. No child trace is assumed. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdCompletedReturn
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdNodeSpec NLAPolynomialHalfGcdAlgebra
open NLAPolynomialHalfGcdLift NLAPolynomialHalfGcdBounds
open NLAPolynomialFirstReturn (parentCount parentSource inputPolynomial)
open NLAPolynomialMatrixJoin (entry)
open NLAResultantScalarFactorMachine (word)

attribute [local irreducible] NLAPolynomialHalfGcdProgram.rootProgram
  NLAPolynomialHalfGcdProgram.address NLAPolynomialHalfGcdProgram.blockLengths

theorem completed_return_tables (radix P M : ℕ) (u v f g : Polynomial ℂ)
    (childInitial childFinal : MachineState) (child : Completed radix u v childInitial childFinal)
    (values : List ℕ) (hParent : values.getD 0 0 = P) (hSecond : values.getD 1 0 = M)
    (hChildSize : u.natDegree+1 ≤ P) (hM : M ≤ P)
    (hf : f.degree < (P : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hFBefore : values.getD 2 0+2*P ≤ childFinal.indices 1601)
    (hGBefore : values.getD 3 0+2*M ≤ childFinal.indices 1601)
    (hFWords : ∀ i < P, readComplex childFinal.memory (childFinal.indices 1600+values.getD 2 0) i = f.coeff i)
    (hGWords : ∀ i < M, readComplex childFinal.memory (childFinal.indices 1600+values.getD 3 0) i = g.coeff i) :
    let R := partialTransform ((u.natDegree+1)/2) u v
    (∀ r < 6, parentCount childFinal values r ≤ P) ∧
      (∀ r < 6, (inputPolynomial R.a R.b R.c R.d f g r).degree < (parentCount childFinal values r : WithBot ℕ)) ∧
      (∀ r < 6, parentSource childFinal values r+2*parentCount childFinal values r ≤
        childFinal.indices 1600+childFinal.indices 1601) ∧
      (∀ r < 6, ∀ i < parentCount childFinal values r,
        readComplex childFinal.memory (parentSource childFinal values r) i =
          (inputPolynomial R.a R.b R.c R.d f g r).coeff i) := by
  dsimp only
  let R := partialTransform ((u.natDegree+1)/2) u v
  have count := child.count_le_rank.trans hChildSize
  have support (r : ℕ) (hr : r < 4) := child.matrix_support r hr
  have before := child.matrix_before_frontier
  obtain ⟨wa,wb,wc,wd⟩ := child.matrix_words
  refine ⟨?_,?_,?_,?_⟩
  · intro r hr
    interval_cases r
    · exact count
    · exact count
    · exact count
    · exact count
    · change values.getD 0 0 ≤ P;rw [hParent]
    · change values.getD 1 0 ≤ P;rw [hSecond];exact hM
  · intro r hr
    interval_cases r
    · simpa only [inputPolynomial,parentCount,ite_true,show (0:ℕ)<4 by decide,entry] using support 0 (by decide)
    · simpa only [inputPolynomial,parentCount,ite_true,show (1:ℕ)<4 by decide,entry] using support 1 (by decide)
    · simpa only [inputPolynomial,parentCount,ite_true,show (2:ℕ)<4 by decide,entry] using support 2 (by decide)
    · simpa only [inputPolynomial,parentCount,ite_true,show (3:ℕ)<4 by decide,entry] using support 3 (by decide)
    · change f.degree < (values.getD 0 0 : WithBot ℕ);rw [hParent];exact hf
    · change g.degree < (values.getD 1 0 : WithBot ℕ);rw [hSecond];exact hg
  · intro r hr
    interval_cases r
    · change childFinal.indices 1600+childFinal.indices 1608+2*childFinal.indices 1609 ≤ _;omega
    · change childFinal.indices 1600+childFinal.indices 1608+2*childFinal.indices 1609+2*childFinal.indices 1609 ≤ _;omega
    · change childFinal.indices 1600+childFinal.indices 1608+4*childFinal.indices 1609+2*childFinal.indices 1609 ≤ _;omega
    · change childFinal.indices 1600+childFinal.indices 1608+6*childFinal.indices 1609+2*childFinal.indices 1609 ≤ _;omega
    · change childFinal.indices 1600+values.getD 2 0+2*values.getD 0 0 ≤ _;rw [hParent];omega
    · change childFinal.indices 1600+values.getD 3 0+2*values.getD 1 0 ≤ _;rw [hSecond];omega
  · intro r hr i hi
    interval_cases r
    · simpa [parentSource,parentCount,inputPolynomial,child.arena] using wa i hi
    · simpa [parentSource,parentCount,inputPolynomial,child.arena] using wb i hi
    · simpa [parentSource,parentCount,inputPolynomial,child.arena] using wc i hi
    · simpa [parentSource,parentCount,inputPolynomial,child.arena] using wd i hi
    · change i < values.getD 0 0 at hi;rw [hParent] at hi;exact hFWords i hi
    · change i < values.getD 1 0 at hi;rw [hSecond] at hi;exact hGWords i hi

theorem completed_high_return (radix P M shift B : ℕ) (hk : 2 ≤ radix) (hP : 0 < P)
    (second : Bool) (f g : Polynomial ℂ) (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree)
    (hShift : shift ≤ f.natDegree) (hParentSize : f.natDegree+1 ≤ P) (hM : M ≤ P)
    (hfDegree : f.degree < (P : WithBot ℕ)) (hgDegree : g.degree < (M : WithBot ℕ))
    (childInitial current : MachineState)
    (child : Completed radix (highPart shift f) (highPart shift g) childInitial current)
    (values : List ℕ) (scalars : ℕ → ℝ)
    (hLength : values.length = 31) (hBound : ∀ q ∈ values, q ≤ B)
    (hParent : values.getD 0 0 = P) (hSecond : values.getD 1 0 = M)
    (hStage : values.getD 6 0 = if second then 2 else 1)
    (hShiftValue : values.getD (if second then 28 else 15) 0 = shift)
    (hDegreeValue : values.getD (if second then 12 else 10) 0 = f.natDegree)
    (hAlpha : Complex.mk (scalars (if second then 6 else 2)) (scalars (if second then 7 else 3)) = f.leadingCoeff)
    (hCursor : 39 ≤ current.indices 1590)
    (hNaturals : ∀ i < 31, current.memory (current.indices 1605+(current.indices 1590-39)+i) = (values.getD i 0 : ℝ))
    (hScalars : ∀ i < 8, current.memory (current.indices 1605+current.indices 1590-8+i) = scalars i)
    (hFBefore : values.getD 2 0+2*P ≤ current.indices 1601)
    (hGBefore : values.getD 3 0+2*M ≤ current.indices 1601)
    (hFWords : ∀ i < P, readComplex current.memory (current.indices 1600+values.getD 2 0) i = f.coeff i)
    (hGWords : ∀ i < M, readComplex current.memory (current.indices 1600+values.getD 3 0) i = g.coeff i) :
    let cut := (f.natDegree-shift+1)/2
    let R := partialTransform (shift+cut) f g
    let outRel := current.indices 1601+12*P
    let stride := (4+67*radix)*P
    ∃ ticks final, execute (NLAPolynomialHalfGcdProgram.rootProgram radix) ticks current = some final ∧
      final.pc = NLAPolynomialHalfGcdProgram.address radix (if second then 17 else 9) ∧
      final.indices 1601 = outRel+4*stride ∧ final.indices 1517 = outRel ∧
      final.indices 1518 = outRel+2*stride ∧ final.indices 1519 = 2*P-1 ∧
      final.indices 1590 = current.indices 1590-39 ∧
      (∀ i < 2*P-1, readComplex final.memory (current.indices 1600+outRel) i = (act R f g).1.coeff i) ∧
      (∀ i < 2*P-1, readComplex final.memory (current.indices 1600+outRel+2*stride) i = (act R f g).2.coeff i) ∧
      word final 32 33 = Complex.mk (scalars 0) (scalars 1)*NLAPolynomialResultantPrefix.prefixWeight (shift+cut) f g ∧
      (∀ i < 31, i ≠ 17 → i ≠ 18 → i ≠ 19 → i ≠ 20 → final.indices (1500+i) = values.getD i 0) ∧
      (∀ i, 2 ≤ i → i < 8 → final.registers (32+i) = scalars i) ∧
      (∀ x, x < current.indices 1600+current.indices 1601 ∨ current.indices 1600+outRel+4*stride ≤ x →
        final.memory x = current.memory x) ∧
      (∀ i, 1600 ≤ i → i ≠ 1601 → i ≠ 1606 → i ≠ 1607 → i ≠ 1622 → i ≠ 1623 → i ≠ 1624 →
        final.indices i = current.indices i) ∧
      (∀ i, 40 ≤ i → final.registers i = current.registers i) ∧
      ticks ≤ 4*NLAToomRootExecution.rootClock radix P+44*(2*P-1)+114*P+341*Nat.clog 2 (B+1)+
        NLAPolynomialResultantLiftFactorMachine.liftClock shift (f.natDegree-shift) (current.indices 1620)+805 := by
  dsimp only
  let cut := (f.natDegree-shift+1)/2
  let T := partialTransform cut (highPart shift f) (highPart shift g)
  obtain ⟨matrixEq,degreeFull,leadingFull,nonzeroFull,weightFull,countBound,countParent⟩ :=
    NLAPolynomialHalfGcdChildSemantics.completed_high_child_fields radix shift f g hf hShift hOrder childInitial current child
  obtain ⟨counts,degrees,before,words⟩ := completed_return_tables radix P M (highPart shift f) (highPart shift g) f g
    childInitial current child values hParent hSecond
    (by rw [highPart_natDegree];omega) hM hfDegree hgDegree hFBefore hGBefore hFWords hGWords
  let ready : MachineState := {
    current with
    pc := NLAPolynomialHalfGcdProgram.address radix 6
    indices := Function.update current.indices 1550 0 }
  have indexReady (i : ℕ) (hi : i ≠ 1550) : ready.indices i = current.indices i :=
    Function.update_of_ne hi _ _
  have enter : execute (NLAPolynomialHalfGcdProgram.rootProgram radix) 2 current = some ready := by
    have e := NLAPolynomialHalfGcdProgram.completed_execute radix current child.pc
    simpa only [ready,show 0 < current.indices 1590 by omega,ite_true] using e
  have countsR (r : ℕ) (hr : r < 6) : parentCount ready values r ≤ P := by
    simpa only [parentCount,indexReady 1609 (by decide)] using counts r hr
  have degreesR (r : ℕ) (hr : r < 6) :
      (inputPolynomial T.a T.b T.c T.d f g r).degree < (parentCount ready values r : WithBot ℕ) := by
    simpa only [parentCount,indexReady 1609 (by decide),highPart_natDegree] using degrees r hr
  have sourceR (r : ℕ) : parentSource ready values r = parentSource current values r := by
    cases r with
    | zero => simp [parentSource,indexReady]
    | succ r => cases r with
      | zero => simp [parentSource,indexReady]
      | succ r => cases r with
        | zero => simp [parentSource,indexReady]
        | succ r => cases r with
          | zero => simp [parentSource,indexReady]
          | succ r => cases r <;> simp [parentSource,indexReady]
  have beforeR (r : ℕ) (hr : r < 6) : parentSource ready values r+2*parentCount ready values r ≤
      current.indices 1600+current.indices 1601 := by
    simpa only [sourceR,parentCount,indexReady 1609 (by decide)] using before r hr
  have wordsR (r : ℕ) (hr : r < 6) (i : ℕ) (hi : i < parentCount ready values r) :
      readComplex ready.memory (parentSource ready values r) i = (inputPolynomial T.a T.b T.c T.d f g r).coeff i := by
    have hi' : i < parentCount current values r := by simpa only [parentCount,indexReady 1609 (by decide)] using hi
    simpa only [sourceR,highPart_natDegree] using words r hr i hi'
  obtain ⟨tr,final,er,pcF,frontF,cF,dF,countF,cursorF,wordsCF,wordsDF,weightF,parentF,scalarF,memF,metaF,regF,costF⟩ :=
    NLAPolynomialHalfGcdReturnStage.return_lift_segment radix P (current.indices 1600) (current.indices 1601) B hk hP
      second values scalars hLength hBound hParent hStage T.a T.b T.c T.d f g ready rfl
      (by simpa only [indexReady 1590 (by decide)] using hCursor)
      (by intro i hi;change current.memory (ready.indices 1605+(ready.indices 1590-39)+i) = _
          rw [indexReady 1605 (by decide),indexReady 1590 (by decide)];exact hNaturals i hi)
      (by intro i hi;change current.memory (ready.indices 1605+ready.indices 1590-8+i) = _
          rw [indexReady 1605 (by decide),indexReady 1590 (by decide)];exact hScalars i hi)
      (indexReady 1600 (by decide)) (indexReady 1601 (by decide)) countsR degreesR beforeR wordsR
      (by rw [hAlpha];exact leadingCoeff_ne_zero.mpr hf)
  have all := NLAScalarTrialSelector.execute_trans _ 2 tr current ready final enter er
  have T_eq : T = partialTransform (shift+cut) f g := matrixEq
  have weightFinal : word final 32 33 = Complex.mk (scalars 0) (scalars 1)*
      NLAPolynomialResultantPrefix.prefixWeight (shift+cut) f g := by
    rw [hShiftValue,hDegreeValue,hAlpha,indexReady 1620 (by decide)] at weightF
    change word final 32 33 = Complex.mk (scalars 0) (scalars 1)*_ at weightF
    rw [show word ready 52 53 = word current 52 53 by rfl,
      show word ready 50 51 = word current 50 51 by rfl,show word ready 48 49 = word current 48 49 by rfl,
      weightFull] at weightF
    exact weightF
  refine ⟨2+tr,final,all,pcF,frontF,cF,dF,countF,?_,?_,?_,weightFinal,parentF,scalarF,?_,?_,regF,?_⟩
  · simpa only [indexReady 1590 (by decide)] using cursorF
  · simpa only [act,T_eq] using wordsCF
  · simpa only [act,T_eq] using wordsDF
  · exact memF
  · intro i hi h1 h6 h7 h22 h23 h24
    exact (metaF i hi h1 h6 h7 h22 h23 h24).trans (indexReady i (by omega))
  · rw [hShiftValue,hDegreeValue,indexReady 1620 (by decide)] at costF
    omega

end NLAPolynomialHalfGcdCompletedReturn
end
