module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdProgramWork
public import SpectralRegularisation.Implementation.PolynomialBalancedHalfGcdWork

@[expose] public section

/-! Actual Euclidean matrix prefix followed by the second recursive entry
of the SAME root controller. The only table premises are ordinary prior
matrix/quotient and D/remainder words. No prepared E(Q)R, high parts, frame
or recursive execution is an input. The global induction must prove the
explicit fresh-arena/stack separation below. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdSecondCall
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdLift
open NLAPolynomialHalfGcdProgram
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAPolynomialRemainderTrim (effectiveCount)

attribute [local irreducible] rootProgram address blockLengths
  NLAPolynomialEuclideanMatrix.matrixProgram NLAPolynomialSecondChildEntry.entryProgram

theorem matrix_input_tables (s : MachineState) (R : Transform ℂ) (q : Polynomial ℂ)
    (hSupport : ∀ r < 4, (NLAPolynomialMatrixJoin.entry R r).degree < (s.indices 1609 : WithBot ℕ))
    (hMatrix : TransformWords s.memory (s.indices 1600+s.indices 1608) (s.indices 1609) R)
    (hEnd : s.indices 1608+8*s.indices 1609 ≤ s.indices 1601)
    (hQDegree : q.degree < (s.indices 1525 : WithBot ℕ))
    (hQEnd : s.indices 1524+2*s.indices 1525 ≤ s.indices 1601)
    (hQWords : ∀ i < s.indices 1525, readComplex s.memory (s.indices 1600+s.indices 1524) i = q.coeff i) :
    (∀ r < 5, (NLAPolynomialEuclideanMatrix.inputPolynomial R.a R.b R.c R.d q r).degree <
      (NLAPolynomialEuclideanMatrix.inputCount s r : WithBot ℕ)) ∧
      (∀ r < 5, NLAPolynomialEuclideanMatrix.inputSource s r+2*NLAPolynomialEuclideanMatrix.inputCount s r ≤
        s.indices 1600+s.indices 1601) ∧
      (∀ r < 5, ∀ i < NLAPolynomialEuclideanMatrix.inputCount s r,
        readComplex s.memory (NLAPolynomialEuclideanMatrix.inputSource s r) i =
          (NLAPolynomialEuclideanMatrix.inputPolynomial R.a R.b R.c R.d q r).coeff i) := by
  open NLAPolynomialEuclideanMatrix in
    obtain ⟨wa,wb,wc,wd⟩ := hMatrix
    refine ⟨?_,?_,?_⟩
    · intro r hr
      interval_cases r
      · exact hSupport 0 (by decide)
      · exact hSupport 1 (by decide)
      · exact hSupport 2 (by decide)
      · exact hSupport 3 (by decide)
      · exact hQDegree
    · intro r hr
      interval_cases r <;> simp only [inputSource,inputCount,show (0:ℕ)<4 by decide,show (1:ℕ)<4 by decide,
        show (2:ℕ)<4 by decide,show (3:ℕ)<4 by decide,show ¬(4:ℕ)<4 by decide,ite_true,ite_false] <;> omega
    · intro r hr i hi
      interval_cases r
      · exact wa i hi
      · exact wb i hi
      · exact wc i hi
      · exact wd i hi
      · exact hQWords i hi

theorem prefix_matrix_second_entry (radix big cut : ℕ) (hk : 2 ≤ radix) (f g : Polynomial ℂ)
    (hOrder : g.natDegree ≤ f.natDegree) (initial : MachineState) (hpc : initial.pc = address radix 15) :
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
    ∃ ticks stage child,
      execute (rootProgram radix) ticks initial = some child ∧ child.pc = 0 ∧
      stage.pc = address radix 18 ∧ stage.indices 1522 = erRel ∧ stage.indices 1523 = P ∧ stage.indices 1601 = stageFrontier ∧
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
  intro hD hLower hParent hCut hDegreeD hCountD hCountR hMatrixCount hSupport hMatrix hEnd hQDegree hQEnd hQWords hDBefore hRBefore hDWords hRWords hStack
  obtain ⟨degrees,before,words⟩ := matrix_input_tables initial R (C/D) hSupport hMatrix hEnd hQDegree hQEnd hQWords
  obtain ⟨tm,vm,em,sm,pcM,wordsM,pointerM,countM,frontM,memM,metaM,regM,costM⟩ :=
    NLAPolynomialEuclideanMatrix.matrixProgram_correct radix hk R.a R.b R.c R.d (C/D) {initial with pc := 0} rfl
      (by rw [hParent];omega) (by rw [hParent];exact hMatrixCount) degrees before words
  dsimp only at pointerM countM frontM wordsM memM metaM regM costM
  simp only [hParent] at pointerM countM frontM wordsM memM costM
  let stage := callResult radix 15 18 vm
  have first := execute_call radix 15 18 (NLAPolynomialEuclideanMatrix.matrixProgram radix) (by decide) rfl initial vm hpc tm em sm
  have old (i : ℕ) (hi : 1500 ≤ i) (hRange : i < 1550 ∨ 1570 ≤ i) (h22 : i ≠ 1522) (h23 : i ≠ 1523) (h1 : i ≠ 1601) :
      stage.indices i = initial.indices i := metaM i hi hRange h22 h23 h1
  have arenaM : stage.indices 1600 = initial.indices 1600 := old 1600 (by decide) (Or.inr (by decide)) (by decide) (by decide) (by decide)
  have stackM : stage.indices 1605 = initial.indices 1605 := old 1605 (by decide) (Or.inr (by decide)) (by decide) (by decide) (by decide)
  have cursorM : stage.indices 1590 = initial.indices 1590 := old 1590 (by decide) (Or.inr (by decide)) (by decide) (by decide) (by decide)
  have frontierM : stage.indices 1601 = stageFrontier := frontM
  have ptrM : stage.indices 1522 = erRel := by
    change vm.indices 1522 = _
    rw [pointerM]
    change initial.indices 1600+initial.indices 1601+2+14*W+8*stride-initial.indices 1600 = erRel
    dsimp only [erRel]
    omega
  have cntM : stage.indices 1523 = P := countM
  have coeffsM (r : ℕ) (hr : r < 4) (i : ℕ) (hi : i < P) :
      readComplex stage.memory (initial.indices 1600+erRel+2*P*r) i =
        (NLAPolynomialEuclideanMatrix.outputPolynomial R.a R.b R.c R.d (C/D) r).coeff i := by
    have e := wordsM r hr i hi
    change readComplex vm.memory _ i = _
    convert e using 1
    congr 1
    dsimp only [P,erRel,W,stride]
    ring
  have matrixM : TransformWords stage.memory (initial.indices 1600+erRel) P (compose (step (C/D)) R) := by
    refine ⟨?_,?_,?_,?_⟩ <;> intro i hi
    · simpa [NLAPolynomialEuclideanMatrix.outputPolynomial,compose,NLAPolynomialHalfGcdAlgebra.step] using coeffsM 0 (by decide) i hi
    · simpa [NLAPolynomialEuclideanMatrix.outputPolynomial,compose,NLAPolynomialHalfGcdAlgebra.step] using coeffsM 1 (by decide) i hi
    · have e := coeffsM 2 (by decide) i hi
      rw [show 2*P*2 = 4*P by omega] at e
      simpa [NLAPolynomialEuclideanMatrix.outputPolynomial,compose,NLAPolynomialHalfGcdAlgebra.step,sub_eq_add_neg] using e
    · have e := coeffsM 3 (by decide) i hi
      rw [show 2*P*3 = 6*P by omega] at e
      simpa [NLAPolynomialEuclideanMatrix.outputPolynomial,compose,NLAPolynomialHalfGcdAlgebra.step,sub_eq_add_neg] using e
  have supportM (r : ℕ) (hr : r < 4) : (NLAPolynomialMatrixJoin.entry (compose (step (C/D)) R) r).degree < (P : WithBot ℕ) := by
    have e : (NLAPolynomialEuclideanMatrix.outputPolynomial R.a R.b R.c R.d (C/D) r).degree < (P : WithBot ℕ) :=
      NLAPolynomialEuclideanMatrix.partial_output_support big f g hOrder hD r hr
    interval_cases r <;> simpa [NLAPolynomialMatrixJoin.entry,NLAPolynomialEuclideanMatrix.outputPolynomial,compose,NLAPolynomialHalfGcdAlgebra.step,sub_eq_add_neg] using e
  have beforeM (base count : ℕ) (he : base+2*count ≤ initial.indices 1601) (i : ℕ) (hi : i < count) :
      readComplex stage.memory (initial.indices 1600+base) i = readComplex initial.memory (initial.indices 1600+base) i :=
    NLAPolynomialEuclideanMatrix.readComplex_before initial.memory stage.memory _ count _ i hi (by omega) (fun x hx => memM x (Or.inl hx))
  have growth : initial.indices 1601 ≤ stageFrontier := by
    change initial.indices 1601 ≤ initial.indices 1601+2+14*W+8*stride+8*P
    omega
  have stageDWords (i : ℕ) (hi : i < D.natDegree+1) : readComplex stage.memory (initial.indices 1600+initial.indices 1518) i = D.coeff i :=
    (beforeM _ _ hDBefore i hi).trans (hDWords i hi)
  have stageRWords (i : ℕ) (hi : i < effectiveCount (C%D)) : readComplex stage.memory (initial.indices 1600+initial.indices 1526) i = (C%D).coeff i :=
    (beforeM _ _ hRBefore i hi).trans (hRWords i hi)
  obtain ⟨te,vc,ec,sc,pcC,nC,mC,dRelC,rRelC,workC,frontC,clearC,cursorC,nonzeroC,orderC,natOrderC,degreeDC,degreeRC,wordsDC,wordsRC,naturalsC,scalarsC,memC,metaC,regC,costC⟩ :=
    NLAPolynomialSecondChildEntry.entryProgram_correct cut (initial.indices 1600) (initial.indices 1518) (initial.indices 1526) stageFrontier D (C%D)
      hD (degree_mod_lt C hD) hLower (hDBefore.trans growth) (hRBefore.trans growth)
      {stage with pc := 0} rfl
      ((old 1515 (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide)).trans hCut)
      ((old 1512 (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide)).trans hDegreeD)
      ((old 1514 (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide)).trans hCountD)
      ((old 1527 (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide)).trans hCountR)
      arenaM (old 1518 (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide))
      (old 1526 (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide)) frontierM stageDWords stageRWords
      (Or.inl (by simpa only [stackM,cursorM] using hStack))
  let child := callResult radix 18 0 vc
  have pcChild : child.pc = 0 := by
    change address radix 0 = 0
    simp [address]
  have second := execute_call radix 18 0 NLAPolynomialSecondChildEntry.entryProgram (by decide) rfl stage vc rfl te ec sc
  have all := NLAScalarTrialSelector.execute_trans _ (tm+1) (te+1) initial stage child first second
  have matrixC : TransformWords child.memory (initial.indices 1600+erRel) P (compose (step (C/D)) R) := by
    obtain ⟨wa,wb,wc,wd⟩ := matrixM
    have matrixLimit : initial.indices 1600+erRel+8*P = initial.indices 1600+stageFrontier := by
      dsimp only [stageFrontier]
      omega
    have beforeStack : initial.indices 1600+stageFrontier ≤ initial.indices 1605+initial.indices 1590 := by
      change initial.indices 1600+stageFrontier+2*(N+M) ≤ initial.indices 1605+initial.indices 1590 at hStack
      omega
    have preserve (base : ℕ) (he : base+2*P ≤ initial.indices 1600+stageFrontier) (i : ℕ) (hi : i < P) :
        readComplex child.memory base i = readComplex stage.memory base i :=
      NLAPolynomialEuclideanMatrix.readComplex_before stage.memory child.memory base P _ i hi he
        (fun x hx => memC x (Or.inl hx) (Or.inl (by rw [stackM,cursorM];exact hx.trans_le beforeStack)))
    refine ⟨?_,?_,?_,?_⟩ <;> intro i hi
    · exact (preserve _ (by omega) i hi).trans (wa i hi)
    · exact (preserve _ (by omega) i hi).trans (wb i hi)
    · exact (preserve _ (by omega) i hi).trans (wc i hi)
    · exact (preserve _ (by omega) i hi).trans (wd i hi)
  refine ⟨tm+1+(te+1),stage,child,all,pcChild,rfl,ptrM,cntM,frontierM,matrixM,supportM,nC,mC,dRelC,rRelC,workC,frontC,?_,?_,?_,nonzeroC,orderC,natOrderC,degreeDC,degreeRC,wordsDC,wordsRC,?_,?_,matrixC,regC,?_,?_,?_,?_⟩
  · change vc.indices 1590 = initial.indices 1590+39
    change vc.indices 1590 = stage.indices 1590+39 at cursorC
    rw [cursorM] at cursorC
    exact cursorC
  · exact (metaC 1600 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans arenaM
  · exact (metaC 1605 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stackM
  · intro i hi
    change vc.memory (initial.indices 1605+initial.indices 1590+i) =
      (NLAPolynomialSecondChildEntry.parentValue stage stageFrontier shift (effectiveCount (C%D))
        (initial.indices 1518) (initial.indices 1526) cut i : ℝ)
    have e := naturalsC i hi
    change vc.memory (stage.indices 1605+stage.indices 1590+i) =
      (NLAPolynomialSecondChildEntry.parentValue stage stageFrontier shift (effectiveCount (C%D))
        (initial.indices 1518) (initial.indices 1526) cut i : ℝ) at e
    rw [stackM,cursorM] at e
    exact e
  · intro i hi
    have scalarOld : stage.registers (32+i) = initial.registers (32+i) := regM (32+i) (by omega)
    change vc.memory (initial.indices 1605+initial.indices 1590+31+i) = initial.registers (32+i)
    have e := scalarsC i hi
    change vc.memory (stage.indices 1605+stage.indices 1590+31+i) = stage.registers (32+i) at e
    rw [stackM,cursorM,scalarOld] at e
    exact e
  · intro i hi
    exact (regC i (by omega)).trans (regM i hi)
  · intro i hi
    exact (metaC i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (old i (by omega) (Or.inr (by omega)) (by omega) (by omega) (by omega))
  · intro x hx hs
    have midFrame : stage.memory x = initial.memory x := memM x (by
      change x < initial.indices 1600+initial.indices 1601 ∨ initial.indices 1600+stageFrontier ≤ x
      rcases hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr ((Nat.le_add_right (initial.indices 1600+stageFrontier) (2*(N+M))).trans hx))
    have childFrame : child.memory x = stage.memory x := memC x (by
      rcases hx with hx|hx
      · exact Or.inl (hx.trans_le (Nat.add_le_add_left growth _))
      · exact Or.inr hx) (by simpa only [stackM,cursorM] using hs)
    exact childFrame.trans midFrame
  · change tm ≤ 8*NLAToomRootExecution.rootClock radix W+151*W+88*(2*W-1)+76*P+644 at costM
    change te ≤ 11*(N+M)+276 at costC
    change tm+1+(te+1) ≤ 8*NLAToomRootExecution.rootClock radix W+151*W+88*(2*W-1)+76*P+11*(N+M)+922
    omega

end NLAPolynomialHalfGcdSecondCall
end
