module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdStoppedReturnWork

@[expose] public section

/-! Stronger frontier output of the author's stopped-parent proof, required
for the allocator induction. Reuses the original actual scan/decision/payload
proof verbatim except for retaining their exact preserved-index equation.
No frozen source, code, mathematical postcondition or cost is changed. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdStoppedFrame
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdPrefix
open NLAPolynomialHalfGcdLeading NLAPolynomialResultantPrefix
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdNodeSpec NLAPolynomialHalfGcdStoppedReturn
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)
attribute [local irreducible] rootProgram address blockLengths

theorem scan_stop_completed_frontier (radix N big : ℕ) (f g : Polynomial ℂ) (hf : f ≠ 0)
    (hBig : (f.natDegree+1)/2 ≤ big)
    (hStop : (act (partialTransform big f g) f g).2 = 0 ∨
      (act (partialTransform big f g) f g).2.natDegree < (f.natDegree+1)/2)
    (parentInitial current : MachineState) (hpc : current.pc = address radix 9)
    (hArena : current.indices 1600 = parentInitial.indices 1600)
    (hCursor : current.indices 1590 = parentInitial.indices 1590)
    (hStack : current.indices 1605 = parentInitial.indices 1605)
    (hFrontier : parentInitial.indices 1601 ≤ current.indices 1601)
    (hPositive : 0 < current.indices 1609) (hCount : current.indices 1609 ≤ f.natDegree+1)
    (hEnd : current.indices 1608+8*current.indices 1609 ≤ current.indices 1601)
    (hWords : TransformWords current.memory (parentInitial.indices 1600+current.indices 1608) (current.indices 1609)
      (partialTransform big f g))
    (hSupport : ∀ r < 4, (NLAPolynomialMatrixJoin.entry (partialTransform big f g) r).degree <
      (current.indices 1609 : WithBot ℕ))
    (hWorkCount : current.indices 1519 = N) (hCut : current.indices 1515 = (f.natDegree+1)/2)
    (hDegreeC : (act (partialTransform big f g) f g).1.degree < (N : WithBot ℕ))
    (hDegreeD : (act (partialTransform big f g) f g).2.degree < (N : WithBot ℕ))
    (hCWords : ∀ i < N, readComplex current.memory (current.indices 1600+current.indices 1517) i =
      (act (partialTransform big f g) f g).1.coeff i)
    (hDWords : ∀ i < N, readComplex current.memory (current.indices 1600+current.indices 1518) i =
      (act (partialTransform big f g) f g).2.coeff i)
    (hWeight : word current 32 33 = prefixWeight big f g) (hParity : current.indices 1621 ≤ 1)
    (hDeterminant : determinant (partialTransform big f g) = C ((-1:ℂ)^(current.indices 1621))) :
    ∃ ticks final, execute (rootProgram radix) ticks current = some final ∧
      Completed radix f g parentInitial final ∧ final.indices 1601 = current.indices 1601 ∧ final.memory = current.memory ∧
      (∀ i, 1630 ≤ i → final.indices i = current.indices i) ∧
      (∀ i, 54 ≤ i → final.registers i = current.registers i) ∧ ticks ≤ 24*N+67 := by
  obtain ⟨matrixEq,weightEq⟩ := stopped_prefix _ big hBig f g hStop
  let R := partialTransform big f g
  let C := (act R f g).1
  let D := (act R f g).2
  obtain ⟨tb,v,eb,pcV,degreeC,degreeD,countC,countD,boundC,boundD,flagV,parityV,parityBound,zeroV,
    leadingC,leadingD,weightV,memV,metaV,regV,costV⟩ :=
    NLAPolynomialHalfGcdFirstDecision.first_decision_segment radix N (current.indices 1600)
      (current.indices 1517) (current.indices 1518) ((f.natDegree+1)/2) C D
      (partial_first_ne_zero big f g hf) hDegreeC hDegreeD current hpc hWorkCount rfl rfl rfl hCut hParity hCWords hDWords
  have hStopD : D = 0 ∨ D.natDegree < (f.natDegree+1)/2 := hStop
  have pcStop : v.pc = address radix 21 := by simpa only [hStopD,ite_true] using pcV
  have old (i : ℕ) (hi : 1500 ≤ i) (h11 : i ≠ 1511) (h12 : i ≠ 1512) (h13 : i ≠ 1513)
      (h14 : i ≠ 1514) (h16 : i ≠ 1516) (h21 : i ≠ 1521) (h40 : i ≠ 1540) (h41 : i ≠ 1541) (h50 : i ≠ 1550) :
      v.indices i = current.indices i := metaV i hi h11 h12 h13 h14 h16 h21 h40 h41 h50
  have arenaV : v.indices 1600 = parentInitial.indices 1600 :=
    (old 1600 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hArena
  have cursorV : v.indices 1590 = parentInitial.indices 1590 :=
    (old 1590 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCursor
  have stackV : v.indices 1605 = parentInitial.indices 1605 :=
    (old 1605 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hStack
  have frontierV : v.indices 1601 = current.indices 1601 :=
    old 1601 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have pointerV : v.indices 1608 = current.indices 1608 :=
    old 1608 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have capacityV : v.indices 1609 = current.indices 1609 :=
    old 1609 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨final,ef,completed,memF,metaF,regF⟩ := NLAPolynomialHalfGcdPublishSpec.publish_completed radix f g parentInitial v pcStop
    arenaV cursorV stackV (by rw [frontierV];exact hFrontier)
    (by rw [capacityV];exact hPositive) (by rw [capacityV];exact hCount)
    (by rw [pointerV,capacityV,frontierV];exact hEnd)
    (by rw [memV,pointerV,capacityV,←matrixEq];exact hWords)
    (by rw [capacityV,←matrixEq];exact hSupport)
    (by simpa only [C,R,matrixEq] using degreeC)
    (by simpa only [C,R,matrixEq] using leadingC)
    (weightV.trans (hWeight.trans weightEq)) parityBound
    (by rw [←matrixEq,parityV];exact hDeterminant)
  have all := NLAScalarTrialSelector.execute_trans _ tb 11 current v final eb ef
  refine ⟨tb+11,final,all,completed,(metaF 1601 (by decide) (by decide) (by decide)).trans frontierV,memF.trans memV,?_,?_,by omega⟩
  · intro i hi
    exact (metaF i (by omega) (by omega) (by omega)).trans
      (old i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · intro i hi
    exact (regF i (Or.inr hi)).trans (regV i (by omega))


end NLAPolynomialHalfGcdStoppedFrame
end
