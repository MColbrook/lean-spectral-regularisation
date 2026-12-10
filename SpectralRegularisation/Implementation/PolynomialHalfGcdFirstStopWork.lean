module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdCompletedReturnWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdStoppedFrameWork

@[expose] public section

/-! Complete stopped-parent case after a genuinely completed first child.
Every return, product, scalar lift, decision and payload trace is derived
from the SAME root program. The global induction still has to construct the
child trace and establish the saved-frame/input-layout invariants. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdFirstStop
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdLift NLAPolynomialHalfGcdBounds
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdNodeSpec
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

attribute [local irreducible] rootProgram address blockLengths

theorem first_child_stop_completed (radix M B : ℕ) (hk : 2 ≤ radix)
    (f g : Polynomial ℂ) (hf : f ≠ 0) (hNonconstant : 0 < f.natDegree)
    (hOrder : g.natDegree ≤ f.natDegree) (hM : M ≤ f.natDegree+1)
    (hgDegree : g.degree < (M : WithBot ℕ))
    (parentInitial childInitial current : MachineState)
    (child : Completed radix (highPart ((f.natDegree+1)/2) f) (highPart ((f.natDegree+1)/2) g) childInitial current)
    (values : List ℕ) (scalars : ℕ → ℝ) (hLength : values.length = 31) (hBound : ∀ q ∈ values, q ≤ B)
    (hParent : values.getD 0 0 = f.natDegree+1) (hSecond : values.getD 1 0 = M)
    (hStage : values.getD 6 0 = 1) (hShift : values.getD 15 0 = (f.natDegree+1)/2)
    (hDegree : values.getD 10 0 = f.natDegree)
    (hAlpha : Complex.mk (scalars 2) (scalars 3) = f.leadingCoeff)
    (hWeightOne : Complex.mk (scalars 0) (scalars 1) = 1)
    (hArena : current.indices 1600 = parentInitial.indices 1600)
    (hCursor : current.indices 1590 = parentInitial.indices 1590+39)
    (hStack : current.indices 1605 = parentInitial.indices 1605)
    (hFrontier : parentInitial.indices 1601 ≤ current.indices 1601)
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
    let finish := current.indices 1601+12*P+4*((4+67*radix)*P)
    (act R f g).2 = 0 ∨ (act R f g).2.natDegree < m →
    ∃ ticks final, execute (rootProgram radix) ticks current = some final ∧
      Completed radix f g parentInitial final ∧ final.indices 1601 = finish ∧
      (∀ x, x < current.indices 1600+current.indices 1601 ∨ current.indices 1600+finish ≤ x →
        final.memory x = current.memory x) ∧
      (∀ i, 1630 ≤ i → final.indices i = current.indices i) ∧
      (∀ i, 54 ≤ i → final.registers i = current.registers i) ∧
      ticks ≤ 4*NLAToomRootExecution.rootClock radix P+44*(2*P-1)+114*P+341*Nat.clog 2 (B+1)+
        NLAPolynomialResultantLiftFactorMachine.liftClock m (f.natDegree-m) (current.indices 1620)+24*(2*P-1)+872 := by
  dsimp only
  let P := f.natDegree+1
  let m := P/2
  let c := (f.natDegree-m+1)/2
  let R := partialTransform (m+c) f g
  let outRel := current.indices 1601+12*P
  let stride := (4+67*radix)*P
  intro hStop
  change (act R f g).2 = 0 ∨ (act R f g).2.natDegree < m at hStop
  have hm : m ≤ f.natDegree := by dsimp [m,P];omega
  have hfDegree : f.degree < (P : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast (by dsimp [P];omega : f.natDegree < P))
  obtain ⟨tr,z,er,pcZ,frontZ,cZ,dZ,countZ,cursorZ,wordsCZ,wordsDZ,weightZ,parentZ,scalarsZ,memZ,metaZ,regZ,costZ⟩ :=
    NLAPolynomialHalfGcdCompletedReturn.completed_high_return radix P M m B hk (by dsimp [P];omega) false f g hf hOrder hm
      le_rfl hM hfDegree hgDegree childInitial current child values scalars hLength hBound hParent hSecond
      hStage hShift hDegree hAlpha (by omega) hNaturals hScalars hFBefore hGBefore hFWords hGWords
  have old (i : ℕ) (hi : 1600 ≤ i) (h1 : i ≠ 1601) (h6 : i ≠ 1606) (h7 : i ≠ 1607)
      (h22 : i ≠ 1622) (h23 : i ≠ 1623) (h24 : i ≠ 1624) : z.indices i = current.indices i :=
    metaZ i hi h1 h6 h7 h22 h23 h24
  have pointerZ : z.indices 1608 = current.indices 1608 := old 1608 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have rootCountZ : z.indices 1609 = current.indices 1609 := old 1609 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have arenaZ : z.indices 1600 = current.indices 1600 := old 1600 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have stackZ : z.indices 1605 = current.indices 1605 := old 1605 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have parityZ : z.indices 1621 = current.indices 1621 := old 1621 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have highEq : partialTransform (((highPart m f).natDegree+1)/2) (highPart m f) (highPart m g) = R := by
    simpa only [highPart_natDegree] using
      (NLAPolynomialHalfGcdChildSemantics.completed_high_child_fields radix m f g hf hm hOrder childInitial current child).1
  have oldArena : childInitial.indices 1600 = parentInitial.indices 1600 := child.arena.symm.trans hArena
  have oldWords : TransformWords current.memory (parentInitial.indices 1600+current.indices 1608) (current.indices 1609) R := by
    rw [←highEq]
    simpa only [oldArena] using child.matrix_words
  have wordsR : TransformWords z.memory (parentInitial.indices 1600+z.indices 1608) (z.indices 1609) R := by
    rw [pointerZ,rootCountZ]
    obtain ⟨wa,wb,wc,wd⟩ := oldWords
    have frame (base : ℕ) (he : base+2*current.indices 1609 ≤ current.indices 1600+current.indices 1601)
        (i : ℕ) (hi : i < current.indices 1609) : readComplex z.memory base i = readComplex current.memory base i :=
      NLAPolynomialEuclideanMatrix.readComplex_before current.memory z.memory base _ _ i hi he (fun x hx => memZ x (Or.inl hx))
    have matrixEnd := child.matrix_before_frontier
    refine ⟨?_,?_,?_,?_⟩ <;> intro i hi
    · exact (frame _ (by rw [hArena];omega) i hi).trans (wa i hi)
    · exact (frame _ (by rw [hArena];omega) i hi).trans (wb i hi)
    · exact (frame _ (by rw [hArena];omega) i hi).trans (wc i hi)
    · exact (frame _ (by rw [hArena];omega) i hi).trans (wd i hi)
  have supportR : ∀ r < 4, (NLAPolynomialMatrixJoin.entry R r).degree < (z.indices 1609 : WithBot ℕ) := by
    rw [rootCountZ,←highEq]
    exact child.matrix_support
  have countBound : z.indices 1609 ≤ f.natDegree+1 := by
    rw [rootCountZ]
    have bound := child.count_le_rank
    rw [highPart_natDegree] at bound
    omega
  have weightR : word z 32 33 = NLAPolynomialResultantPrefix.prefixWeight (m+c) f g := by
    rw [hWeightOne,one_mul] at weightZ
    exact weightZ
  have determinantR : determinant R = C ((-1:ℂ)^(z.indices 1621)) := by
    rw [←highEq,parityZ]
    exact child.determinant.trans (congrArg C child.determinant_sign)
  have degreeC : (act R f g).1.degree < ((2*P-1 : ℕ) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by
      have b : (act R f g).1.natDegree ≤ f.natDegree := partial_first_natDegree_le (m+c) f g hOrder
      have hp : f.natDegree < 2*P-1 := by dsimp [P];omega
      exact_mod_cast b.trans_lt hp)
  have degreeD : (act R f g).2.degree < ((2*P-1 : ℕ) : WithBot ℕ) := by
    by_cases hD : (act R f g).2 = 0
    · simp [hD]
    · rw [degree_eq_natDegree hD]
      have hd : (act R f g).2.natDegree < m := hStop.resolve_left hD
      have hmN : m ≤ 2*P-1 := by dsimp [m,P];omega
      exact_mod_cast hd.trans_le hmN
  have cutZ : z.indices 1515 = (f.natDegree+1)/2 := by
    exact (parentZ 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hShift
  obtain ⟨ts,final,es,completed,frontF,memF,metaF,regF,costF⟩ :=
    NLAPolynomialHalfGcdStoppedFrame.scan_stop_completed_frontier radix (2*P-1) (m+c) f g hf (by omega) hStop parentInitial z pcZ
      (arenaZ.trans hArena) (by rw [cursorZ,hCursor];omega) (stackZ.trans hStack)
      (by rw [frontZ];omega)
      (by rw [rootCountZ];exact child.count_positive) countBound
      (by rw [pointerZ,rootCountZ,frontZ];have h:=child.matrix_before_frontier;omega)
      wordsR supportR countZ cutZ degreeC degreeD
      (by intro i hi;rw [arenaZ,cZ];exact wordsCZ i hi)
      (by intro i hi;rw [arenaZ,dZ];simpa only [Nat.add_assoc] using wordsDZ i hi)
      weightR (by rw [parityZ];exact child.parity_bound) determinantR
  have all := NLAScalarTrialSelector.execute_trans _ tr ts current z final er es
  refine ⟨tr+ts,final,all,completed,?_,?_,?_,?_,?_⟩
  · exact frontF.trans frontZ
  · intro x hx
    rw [memF]
    apply memZ x
    simpa only [Nat.add_assoc] using hx
  · intro i hi
    exact (metaF i hi).trans (old i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · intro i hi
    exact (regF i hi).trans (regZ i (by omega))
  · change tr+ts ≤ 4*NLAToomRootExecution.rootClock radix P+44*(2*P-1)+114*P+341*Nat.clog 2 (B+1)+
      NLAPolynomialResultantLiftFactorMachine.liftClock m (f.natDegree-m) (current.indices 1620)+24*(2*P-1)+872
    omega

end NLAPolynomialHalfGcdFirstStop
end
