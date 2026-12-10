module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdPublishSpecWork

@[expose] public section

/-! Actual final matrix product, determinant-parity composition and payload
in the SAME HGCD controller. Canonical prefix/weight and source-table facts
are explicit semantic invariants of the preceding second return/scan.
There is no supplied product, joined table or execution trace. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdJoinCompletion
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdBounds
open NLAPolynomialHalfGcdNodeSpec NLAPolynomialHalfGcdProgram
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

attribute [local irreducible] rootProgram address blockLengths NLAPolynomialMatrixJoin.joinProgram

theorem join_parity_completed (radix : ℕ) (hk : 2 ≤ radix) (f g : Polynomial ℂ)
    (hOrder : g.natDegree ≤ f.natDegree) (S E : Transform ℂ)
    (hCompose : compose S E = partialTransform ((f.natDegree+1)/2) f g)
    (parentInitial current : MachineState) (hpc : current.pc = address radix 19)
    (hParent : current.indices 1500 = f.natDegree+1)
    (hArena : current.indices 1600 = parentInitial.indices 1600)
    (hCursor : current.indices 1590 = parentInitial.indices 1590)
    (hStack : current.indices 1605 = parentInitial.indices 1605)
    (hFrontier : parentInitial.indices 1601 ≤ current.indices 1601)
    (hCountS : current.indices 1609 ≤ f.natDegree+1) (hCountE : current.indices 1523 ≤ f.natDegree+1)
    (hSupportS : ∀ r < 4, (NLAPolynomialMatrixJoin.entry S r).degree < (current.indices 1609 : WithBot ℕ))
    (hSupportE : ∀ r < 4, (NLAPolynomialMatrixJoin.entry E r).degree < (current.indices 1523 : WithBot ℕ))
    (hEndS : current.indices 1608+8*current.indices 1609 ≤ current.indices 1601)
    (hEndE : current.indices 1522+8*current.indices 1523 ≤ current.indices 1601)
    (hWordsS : TransformWords current.memory (current.indices 1600+current.indices 1608) (current.indices 1609) S)
    (hWordsE : TransformWords current.memory (current.indices 1600+current.indices 1522) (current.indices 1523) E)
    (hDegree : current.indices 1511 = (act (partialTransform ((f.natDegree+1)/2) f g) f g).1.natDegree)
    (hLeading : word current 36 37 = (act (partialTransform ((f.natDegree+1)/2) f g) f g).1.leadingCoeff)
    (hWeight : word current 32 33 = NLAPolynomialResultantPrefix.prefixWeight ((f.natDegree+1)/2) f g)
    (hParityE : current.indices 1516 ≤ 1) (hParityS : current.indices 1621 ≤ 1)
    (hDetS : determinant S = C ((-1:ℂ)^(current.indices 1621)))
    (hDetE : determinant E = C ((-1:ℂ)^(current.indices 1516))) :
    let P := f.natDegree+1
    let stride := (4+67*radix)*P
    let newPointer := current.indices 1601+16*P+8*stride
    let finish := current.indices 1601+24*P+8*stride
    ∃ ticks final, execute (rootProgram radix) ticks current = some final ∧ Completed radix f g parentInitial final ∧
      final.indices 1608 = newPointer ∧ final.indices 1609 = P ∧ final.indices 1601 = finish ∧
      (∀ x, x < current.indices 1600+current.indices 1601 ∨ current.indices 1600+finish ≤ x →
        final.memory x = current.memory x) ∧
      (∀ i, 1700 ≤ i → final.indices i = current.indices i) ∧
      (∀ i, 54 ≤ i → final.registers i = current.registers i) ∧
      ticks ≤ 8*NLAToomRootExecution.rootClock radix P+228*P+88*(2*P-1)+678 := by
  dsimp only
  let P := f.natDegree+1
  let stride := (4+67*radix)*P
  let newPointer := current.indices 1601+16*P+8*stride
  let finish := current.indices 1601+24*P+8*stride
  have rows (memory : ℕ → ℝ) (base count : ℕ) (T : Transform ℂ) (hw : TransformWords memory base count T)
      (r : ℕ) (hr : r < 4) (i : ℕ) (hi : i < count) :
      readComplex memory (base+2*count*r) i = (NLAPolynomialMatrixJoin.entry T r).coeff i := by
    obtain ⟨wa,wb,wc,wd⟩ := hw
    interval_cases r
    · simpa [NLAPolynomialMatrixJoin.entry] using wa i hi
    · simpa [NLAPolynomialMatrixJoin.entry] using wb i hi
    · rw [show 2*count*2 = 4*count by omega]
      exact wc i hi
    · rw [show 2*count*3 = 6*count by omega]
      exact wd i hi
  obtain ⟨tj,vj,ej,sj,pcJ,pointerJ,countJ,zeroJ,frontJ,wordsJ,memJ,metaJ,regJ,costJ⟩ :=
    NLAPolynomialMatrixJoin.joinProgram_correct radix hk S E {current with pc := 0} rfl
      (by rw [hParent];omega) (by rw [hParent];exact hCountS) (by rw [hParent];exact hCountE)
      hSupportS hSupportE hEndS hEndE (rows _ _ _ S hWordsS) (rows _ _ _ E hWordsE)
  dsimp only at pointerJ countJ frontJ wordsJ memJ metaJ regJ costJ
  simp only [hParent] at pointerJ countJ frontJ wordsJ memJ costJ
  let joined := callResult radix 19 20 vj
  have first := execute_call radix 19 20 (NLAPolynomialMatrixJoin.joinProgram radix) (by decide) rfl current vj hpc tj ej sj
  have oldJ (i : ℕ) (hi : 1500 ≤ i) (hRange : i < 1550 ∨ 1570 ≤ i) (h22 : i ≠ 1522) (h23 : i ≠ 1523)
      (h1 : i ≠ 1601) (h6 : i ≠ 1606) (h8 : i ≠ 1608) (h9 : i ≠ 1609) : joined.indices i = current.indices i :=
    metaJ i hi hRange h22 h23 h1 h6 h8 h9
  have ptrJ : joined.indices 1608 = newPointer := by
    change vj.indices 1608 = _
    rw [pointerJ]
    change current.indices 1600+current.indices 1601+16*P+8*stride-current.indices 1600 = newPointer
    dsimp only [newPointer]
    omega
  have cntJ : joined.indices 1609 = P := countJ
  have frontierJ : joined.indices 1601 = finish := frontJ
  have pJ : joined.indices 1516 = current.indices 1516 := oldJ 1516 (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have qJ : joined.indices 1621 = current.indices 1621 := oldJ 1621 (by decide) (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨tp,vp,ep,sp,pcP,parityP,boundP,detP,memP,regsP,metaP,costP⟩ :=
    NLAPolynomialHalfGcdPayload.parityProgram_correct {joined with pc := 0} rfl
      (pJ.trans_le hParityE) (qJ.trans_le hParityS)
  let ready := callResult radix 20 21 vp
  have second := execute_call radix 20 21 NLAPolynomialHalfGcdPayload.parityProgram (by decide) rfl joined vp rfl tp ep sp
  have index (i : ℕ) (hi : 1500 ≤ i) (hRange : i < 1550 ∨ 1570 ≤ i) (h22 : i ≠ 1522) (h23 : i ≠ 1523)
      (h1 : i ≠ 1601) (h6 : i ≠ 1606) (h8 : i ≠ 1608) (h9 : i ≠ 1609) (h16 : i ≠ 1516) (h51 : i ≠ 1551) :
      ready.indices i = current.indices i := (metaP i h16 h51).trans (oldJ i hi hRange h22 h23 h1 h6 h8 h9)
  have reg (i : ℕ) (hi : 32 ≤ i) : ready.registers i = current.registers i :=
    (congrFun regsP i).trans (regJ i hi)
  have ptrReady : ready.indices 1608 = newPointer := (metaP 1608 (by decide) (by decide)).trans ptrJ
  have countReady : ready.indices 1609 = P := (metaP 1609 (by decide) (by decide)).trans cntJ
  have frontierReady : ready.indices 1601 = finish := (metaP 1601 (by decide) (by decide)).trans frontierJ
  have wordsReady : TransformWords ready.memory (parentInitial.indices 1600+ready.indices 1608) (ready.indices 1609)
      (partialTransform ((f.natDegree+1)/2) f g) := by
    rw [ptrReady,countReady]
    change TransformWords vp.memory _ _ _
    rw [memP,←hCompose]
    have coeff (r : ℕ) (hr : r < 4) (i : ℕ) (hi : i < P) :
        readComplex joined.memory (parentInitial.indices 1600+newPointer+2*P*r) i = (NLAPolynomialMatrixJoin.entry (compose S E) r).coeff i := by
      have e := wordsJ r hr i hi
      change readComplex vj.memory _ i = _
      convert e using 1
      congr 1
      rw [←hArena]
      dsimp only [newPointer,stride,P]
      ring
    refine ⟨?_,?_,?_,?_⟩ <;> intro i hi
    · simpa [NLAPolynomialMatrixJoin.entry] using coeff 0 (by decide) i hi
    · simpa [NLAPolynomialMatrixJoin.entry] using coeff 1 (by decide) i hi
    · have e := coeff 2 (by decide) i hi
      rw [show 2*P*2 = 4*P by omega] at e
      exact e
    · have e := coeff 3 (by decide) i hi
      rw [show 2*P*3 = 6*P by omega] at e
      exact e
  have fullSupport (r : ℕ) (hr : r < 4) : (NLAPolynomialMatrixJoin.entry (partialTransform ((f.natDegree+1)/2) f g) r).degree < (P : WithBot ℕ) := by
    have bound := (partialTransform_degree_bound ((f.natDegree+1)/2) f g hOrder).mono (Nat.sub_le _ _)
    have strict : (f.natDegree : WithBot ℕ) < (P : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_self f.natDegree
    obtain ⟨a,b,c,d⟩ := bound
    interval_cases r
    · exact a.trans_lt strict
    · exact b.trans_lt strict
    · exact c.trans_lt strict
    · exact d.trans_lt strict
  have degreeReady : ready.indices 1511 = (act (partialTransform ((f.natDegree+1)/2) f g) f g).1.natDegree :=
    (index 1511 (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hDegree
  have leadingReady : word ready 36 37 = (act (partialTransform ((f.natDegree+1)/2) f g) f g).1.leadingCoeff := by
    have e : word ready 36 37 = word current 36 37 := by apply Complex.ext <;> first | exact reg 36 (by decide) | exact reg 37 (by decide)
    exact e.trans hLeading
  have weightReady : word ready 32 33 = NLAPolynomialResultantPrefix.prefixWeight ((f.natDegree+1)/2) f g := by
    have e : word ready 32 33 = word current 32 33 := by apply Complex.ext <;> first | exact reg 32 (by decide) | exact reg 33 (by decide)
    exact e.trans hWeight
  have determinantReady : determinant (partialTransform ((f.natDegree+1)/2) f g) = C ((-1:ℂ)^(ready.indices 1516)) := by
    rw [←hCompose,determinant_compose,hDetS,hDetE,←map_mul]
    congr 1
    change (-1:ℂ)^(current.indices 1621)*(-1:ℂ)^(current.indices 1516) = (-1:ℂ)^(vp.indices 1516)
    change (-1:ℂ)^(vp.indices 1516) = (-1:ℂ)^(joined.indices 1621)*(-1:ℂ)^(joined.indices 1516) at detP
    rw [qJ,pJ] at detP
    exact detP.symm
  obtain ⟨final,ef,completed,memF,metaF,regF⟩ := NLAPolynomialHalfGcdPublishSpec.publish_completed radix f g parentInitial ready rfl
    ((index 1600 (by decide) (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hArena)
    ((index 1590 (by decide) (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCursor)
    ((index 1605 (by decide) (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hStack)
    (by rw [frontierReady];change parentInitial.indices 1601 ≤ current.indices 1601+24*P+8*stride;omega)
    (by rw [countReady];dsimp [P];omega) (by rw [countReady])
    (by rw [ptrReady,countReady,frontierReady];change current.indices 1601+16*P+8*stride+8*P ≤ current.indices 1601+24*P+8*stride;omega)
    wordsReady (by rw [countReady];exact fullSupport) degreeReady leadingReady weightReady boundP determinantReady
  have all12 := NLAScalarTrialSelector.execute_trans _ (tj+1) (tp+1) current joined ready first second
  have all := NLAScalarTrialSelector.execute_trans _ (tj+1+(tp+1)) 11 current ready final all12 ef
  refine ⟨tj+1+(tp+1)+11,final,all,completed,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (metaF 1608 (by decide) (by decide) (by decide)).trans ptrReady
  · exact (metaF 1609 (by decide) (by decide) (by decide)).trans countReady
  · exact (metaF 1601 (by decide) (by decide) (by decide)).trans frontierReady
  · intro x hx
    rw [memF]
    change vp.memory x = current.memory x
    rw [memP]
    exact memJ x hx
  · intro i hi
    exact (metaF i (by omega) (by omega) (by omega)).trans
      (index i (by omega) (Or.inr (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · intro i hi
    exact (regF i (Or.inr hi)).trans (reg i (by omega))
  · change tj ≤ 8*NLAToomRootExecution.rootClock radix P+228*P+88*(2*P-1)+661 at costJ
    change tj+1+(tp+1)+11 ≤ 8*NLAToomRootExecution.rootClock radix P+228*P+88*(2*P-1)+678
    omega

end NLAPolynomialHalfGcdJoinCompletion
end
