module

public import SpectralRegularisation.Implementation.PolynomialFirstReturnScratchWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdReturnStageWork

@[expose] public section

/-! Actual common return, stage dispatch and first/second scalar lifting in
the SAME recursive code. Child matrix/payload and saved frame are the data
that the recursive induction hypothesis must establish, not trace oracles. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdReturnStageScratch
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdReturnStage
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdAlgebra
open NLAPolynomialFirstReturn (parentCount parentSource inputPolynomial)
open NLAResultantScalarFactorMachine (word)

attribute [local irreducible] rootProgram address blockLengths
  NLAPolynomialFirstReturn.returnProgram NLAPolynomialLiftAccumulate.mappedProgram

theorem return_lift_segment (radix P arena frontier B : ℕ) (hk : 2 ≤ radix) (hPositive : 0 < P)
    (second : Bool) (values : List ℕ) (scalars : ℕ → ℝ)
    (hLength : values.length = 31) (hBound : ∀ q ∈ values, q ≤ B) (hParent : values.getD 0 0 = P)
    (hStage : values.getD 6 0 = if second then 2 else 1)
    (a b c d f g : Polynomial ℂ) (initial : MachineState) (hpc : initial.pc = address radix 6)
    (hCursor : 39 ≤ initial.indices 1590)
    (hNaturals : ∀ i < 31, initial.memory (initial.indices 1605+(initial.indices 1590-39)+i) = (values.getD i 0 : ℝ))
    (hScalars : ∀ i < 8, initial.memory (initial.indices 1605+initial.indices 1590-8+i) = scalars i)
    (hArena : initial.indices 1600 = arena) (hFrontier : initial.indices 1601 = frontier)
    (hCounts : ∀ r < 6, parentCount initial values r ≤ P)
    (hDegrees : ∀ r < 6, (inputPolynomial a b c d f g r).degree < (parentCount initial values r : WithBot ℕ))
    (hBefore : ∀ r < 6, parentSource initial values r+2*parentCount initial values r ≤ arena+frontier)
    (hWords : ∀ r < 6, ∀ i < parentCount initial values r,
      readComplex initial.memory (parentSource initial values r) i = (inputPolynomial a b c d f g r).coeff i)
    (hAlpha : Complex.mk (scalars (if second then 6 else 2)) (scalars (if second then 7 else 3)) ≠ 0) :
    let shift := values.getD (if second then 28 else 15) 0
    let lower := values.getD (if second then 12 else 10) 0-shift
    let childDegree := initial.indices 1620
    let alpha := Complex.mk (scalars (if second then 6 else 2)) (scalars (if second then 7 else 3))
    let stride := (4+67*radix)*P
    let outRel := frontier+12*P
    ∃ ticks final, execute (rootProgram radix) ticks initial = some final ∧
      final.pc = address radix (if second then 17 else 9) ∧
      final.indices 1601 = outRel+4*stride ∧ final.indices 1517 = outRel ∧
      final.indices 1518 = outRel+2*stride ∧ final.indices 1519 = 2*P-1 ∧ final.indices 1520 = 1 ∧
      final.indices 1590 = initial.indices 1590-39 ∧
      (∀ i < 2*P-1, readComplex final.memory (arena+outRel) i = (a*f+b*g).coeff i) ∧
      (∀ i < 2*P-1, readComplex final.memory (arena+outRel+2*stride) i = (c*f+d*g).coeff i) ∧
      word final 32 33 = Complex.mk (scalars 0) (scalars 1)*
        (((-1)^(shift*(lower+childDegree))*word initial 52 53^(shift*shift)*
          (word initial 50 51/alpha)^shift)*word initial 48 49) ∧
      (∀ i < 31, i ≠ 17 → i ≠ 18 → i ≠ 19 → i ≠ 20 → final.indices (1500+i) = values.getD i 0) ∧
      (∀ i, 2 ≤ i → i < 8 → final.registers (32+i) = scalars i) ∧
      (∀ x, x < arena+frontier ∨ arena+outRel+4*stride ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1600 ≤ i → i ≠ 1601 → i ≠ 1606 → i ≠ 1607 → i ≠ 1622 → i ≠ 1623 → i ≠ 1624 →
        final.indices i = initial.indices i) ∧
      (∀ i, 40 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 4*NLAToomRootExecution.rootClock radix P+44*(2*P-1)+114*P+341*Nat.clog 2 (B+1)+
        NLAPolynomialResultantLiftFactorMachine.liftClock shift lower childDegree+803 := by
  dsimp only
  let shift := values.getD (if second then 28 else 15) 0
  let lower := values.getD (if second then 12 else 10) 0-shift
  let alpha := Complex.mk (scalars (if second then 6 else 2)) (scalars (if second then 7 else 3))
  let stride := (4+67*radix)*P
  let outRel := frontier+12*P
  obtain ⟨tr,vr,er,sr,pcR,frontR,cR,dR,countR,oneR,cursorR,wordsCR,wordsDR,parentR,scalarsR,memR,metaR,regR,costR⟩ :=
    NLAPolynomialFirstReturnScratch.returnProgram_correct radix P arena frontier B hk hPositive values scalars hLength hBound hParent
      a b c d f g {initial with pc := 0} rfl hCursor hNaturals hScalars hArena hFrontier hCounts hDegrees hBefore hWords
  let returned := callResult radix 6 7 vr
  have first := execute_call radix 6 7 (NLAPolynomialFirstReturn.returnProgram radix) (by decide) rfl initial vr hpc tr er sr
  have stageR : returned.indices 1506 = if second then 2 else 1 :=
    (parentR 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hStage
  let staged : MachineState :=
    {returned with pc := address radix (if second then 16 else 8),indices := Function.update returned.indices 1551 2}
  have stageTrace : execute (rootProgram radix) 2 returned = some staged := by
    have e := stage_execute radix returned rfl
    rw [stageR] at e
    cases second <;> simpa only [staged,Bool.false_eq_true,ite_false,ite_true,show ¬(2:ℕ)<2 by omega,
      show (1:ℕ)<2 by omega] using e
  have natAt (i : ℕ) (hi : i < 31) (h17 : i ≠ 17) (h18 : i ≠ 18) (h19 : i ≠ 19) (h20 : i ≠ 20) :
      staged.indices (1500+i) = values.getD i 0 := by
    change Function.update returned.indices 1551 2 (1500+i) = _
    rw [Function.update_of_ne (by omega : 1500+i ≠ 1551)]
    exact parentR i hi h17 h18 h19 h20
  have childNat (i : ℕ) (hi : 1600 ≤ i) (h1 : i ≠ 1601) (h6 : i ≠ 1606) (h7 : i ≠ 1607)
      (h22 : i ≠ 1622) (h23 : i ≠ 1623) (h24 : i ≠ 1624) : staged.indices i = initial.indices i := by
    change Function.update returned.indices 1551 2 i = _
    rw [Function.update_of_ne (by omega : i ≠ 1551)]
    exact metaR i hi h1 h6 h7 h22 h23 h24
  have realAt (i : ℕ) (hi : i < 8) : staged.registers (32+i) = scalars i := scalarsR i hi
  have childReal (i : ℕ) (hi : 40 ≤ i) : staged.registers i = initial.registers i := regR i hi
  have shiftS : staged.indices (if second then 1528 else 1515) = shift := by
    cases second with
    | false => simpa [shift] using natAt 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    | true => simpa [shift] using natAt 28 (by decide) (by decide) (by decide) (by decide) (by decide)
  have degreeS : staged.indices (if second then 1512 else 1510) = values.getD (if second then 12 else 10) 0 := by
    cases second with
    | false => simpa using natAt 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    | true => simpa using natAt 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have childS : staged.indices 1620 = initial.indices 1620 :=
    childNat 1620 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have alphaS : word staged (if second then 38 else 34) (if second then 39 else 35) = alpha := by
    cases second with
    | false => simpa [word,alpha] using congrArg₂ Complex.mk (realAt 2 (by decide)) (realAt 3 (by decide))
    | true => simpa [word,alpha] using congrArg₂ Complex.mk (realAt 6 (by decide)) (realAt 7 (by decide))
  have weightS : word staged 32 33 = Complex.mk (scalars 0) (scalars 1) := by
    change Complex.mk (staged.registers (32+0)) (staged.registers (32+1)) = _
    rw [realAt 0 (by decide),realAt 1 (by decide)]
  have betaS : word staged 50 51 = word initial 50 51 := by
    simp only [word,childReal 50 (by decide),childReal 51 (by decide)]
  have deltaS : word staged 52 53 = word initial 52 53 := by
    simp only [word,childReal 52 (by decide),childReal 53 (by decide)]
  have childWeightS : word staged 48 49 = word initial 48 49 := by
    simp only [word,childReal 48 (by decide),childReal 49 (by decide)]
  obtain ⟨tl,vl,el,sl,pcL,weightL,memL,metaL,regL,costL⟩ :=
    NLAPolynomialLiftAccumulate.mappedProgram_correct second {staged with pc := 0} rfl (by
      change word staged (if second then 38 else 34) (if second then 39 else 35) ≠ 0
      rw [alphaS]
      exact hAlpha)
  change word vl 32 33 = word staged 32 33*
    (((-1)^(staged.indices (if second then 1528 else 1515)*
      (staged.indices (if second then 1512 else 1510)-staged.indices (if second then 1528 else 1515)+staged.indices 1620))*
      word staged 52 53^(staged.indices (if second then 1528 else 1515)*staged.indices (if second then 1528 else 1515))*
      (word staged 50 51/word staged (if second then 38 else 34) (if second then 39 else 35))^
        staged.indices (if second then 1528 else 1515))*word staged 48 49) at weightL
  rw [shiftS,degreeS,childS,weightS,betaS,deltaS,childWeightS,alphaS] at weightL
  have last := execute_call radix (if second then 16 else 8) (if second then 17 else 9)
    (NLAPolynomialLiftAccumulate.mappedProgram second) (by cases second <;> decide)
    (by cases second <;> rfl) staged vl rfl tl el sl
  let final := callResult radix (if second then 16 else 8) (if second then 17 else 9) vl
  have both := NLAScalarTrialSelector.execute_trans (rootProgram radix) (tr+1) 2 initial returned staged first stageTrace
  have whole := NLAScalarTrialSelector.execute_trans (rootProgram radix) (tr+1+2) (tl+1) initial staged final both last
  have toReturn (i : ℕ) (hi : 1500 ≤ i) (h50 : i ≠ 1550) (h51 : i ≠ 1551) :
      final.indices i = vr.indices i := by
    change vl.indices i = vr.indices i
    exact (metaL i hi h50).trans (by simpa only [staged,Function.update_of_ne h51] using (show returned.indices i = vr.indices i from rfl))
  refine ⟨tr+1+2+(tl+1),final,whole,rfl,
    (toReturn 1601 (by decide) (by decide) (by decide)).trans frontR,
    (toReturn 1517 (by decide) (by decide) (by decide)).trans cR,
    (toReturn 1518 (by decide) (by decide) (by decide)).trans dR,
    (toReturn 1519 (by decide) (by decide) (by decide)).trans countR,
    (toReturn 1520 (by decide) (by decide) (by decide)).trans oneR,
    (toReturn 1590 (by decide) (by decide) (by decide)).trans cursorR,?_,?_,weightL,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    change readComplex vl.memory _ i = _
    rw [memL]
    exact wordsCR i hi
  · intro i hi
    change readComplex vl.memory _ i = _
    rw [memL]
    exact wordsDR i hi
  · intro i hi h17 h18 h19 h20
    exact (toReturn (1500+i) (by omega) (by omega) (by omega)).trans (parentR i hi h17 h18 h19 h20)
  · intro i hlo hhi
    exact (regL (32+i) (by omega)).trans (realAt i hhi)
  · intro x hx
    change vl.memory x = initial.memory x
    rw [memL]
    exact memR x hx
  · intro i hi h1 h6 h7 h22 h23 h24
    exact (toReturn i (by omega) (by omega) (by omega)).trans (metaR i hi h1 h6 h7 h22 h23 h24)
  · intro i hi
    exact (regL i (by omega)).trans (childReal i hi)
  · change tl ≤ NLAPolynomialResultantLiftFactorMachine.liftClock
      (staged.indices (if second then 1528 else 1515))
      (staged.indices (if second then 1512 else 1510)-staged.indices (if second then 1528 else 1515))
      (staged.indices 1620)+27 at costL
    rw [shiftS,degreeS,childS] at costL
    exact composed_clock P B (NLAToomRootExecution.rootClock radix P)
      (NLAPolynomialResultantLiftFactorMachine.liftClock shift lower (initial.indices 1620)) tr tl costR costL

end NLAPolynomialHalfGcdReturnStageScratch
end
