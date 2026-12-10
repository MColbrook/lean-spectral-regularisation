module

public import SpectralRegularisation.Implementation.PolynomialEuclideanStrongFrameWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdProgramWork

@[expose] public section

/-! Actual continue path through blocks12--14 of the fixed HGCD program:
ordinary nonmonic division, the normalized resultant factor and parity,
then effective remainder-count discovery. The coefficient, degree/leading
and parity data are the actual preceding scan/child invariants. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdDivisionSegment
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdProgram
open NLAResultantScalarFactorMachine (word)

attribute [local irreducible] rootProgram address blockLengths
  NLAPolynomialEuclideanDivision.euclideanProgram NLAPolynomialEuclideanWeight.weightProgram
  NLAPolynomialRemainderTrim.trimProgram

theorem division_weight_trim (radix N arena cRel dRel frontier : ℕ) (hk : 2 ≤ radix)
    (C D : Polynomial ℂ) (hC : C ≠ 0) (hD : D ≠ 0) (hOrder : D.natDegree ≤ C.natDegree)
    (hDegreeC : C.degree < (N : WithBot ℕ))
    (hBeforeC : cRel+2*N ≤ frontier) (hBeforeD : dRel+2*(D.natDegree+1) ≤ frontier)
    (initial : MachineState) (hpc : initial.pc = address radix 12)
    (hCountC : initial.indices 1513 = N) (hCountD : initial.indices 1514 = D.natDegree+1)
    (hArena : initial.indices 1600 = arena) (hCRel : initial.indices 1517 = cRel)
    (hDRel : initial.indices 1518 = dRel) (hFrontier : initial.indices 1601 = frontier)
    (hCachedC : initial.indices 1130 = C.natDegree) (hCachedD : initial.indices 1131 = D.natDegree)
    (hLeadingC : word initial 36 37 = C.leadingCoeff) (hLeadingD : word initial 38 39 = D.leadingCoeff)
    (hParity : initial.indices 1621 ≤ 1)
    (hCWords : ∀ i < N, readComplex initial.memory (arena+cRel) i = C.coeff i)
    (hDWords : ∀ i < D.natDegree+1, readComplex initial.memory (arena+dRel) i = D.coeff i) :
    let M := D.natDegree+1
    let L := N-D.natDegree
    let P := NLATruncatedReciprocalMachine.workCapacity M L
    let K := Nat.clog 2 (max M L)
    let qRel := frontier+4*M+2*N+2*P
    let rRel := frontier+4*M
    let newFrontier := frontier+4*M+2*N+(10+67*radix)*P
    ∃ ticks final, execute (rootProgram radix) ticks initial = some final ∧ final.pc = address radix 15 ∧
      final.indices 1524 = qRel ∧ final.indices 1525 = P ∧ final.indices 1526 = rRel ∧
      final.indices 1527 = NLAPolynomialRemainderTrim.effectiveCount (C%D) ∧ final.indices 1527 ≤ N ∧
      final.indices 1601 = newFrontier ∧ M ≤ P ∧ L ≤ P ∧ 0 < P ∧ P < 2*max 1 (max M L) ∧
      (C%D).degree < (final.indices 1527 : WithBot ℕ) ∧
      (∀ i < P, readComplex final.memory (arena+qRel) i = (C/D).coeff i) ∧
      (∀ i < N, readComplex final.memory (arena+rRel) i = (C%D).coeff i) ∧
      word final 32 33 = word initial 32 33*
        ((-1)^(C.natDegree*D.natDegree)*D.leadingCoeff^C.natDegree/C.leadingCoeff^D.natDegree) ∧
      final.indices 1516 = 1-initial.indices 1621 ∧ final.indices 1516 ≤ 1 ∧
      (-1:ℂ)^(final.indices 1516) = -((-1:ℂ)^(initial.indices 1621)) ∧
      (∀ x, x < arena+frontier ∨ arena+newFrontier ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → i ≠ 1516 → i ≠ 1524 → i ≠ 1525 → i ≠ 1526 → i ≠ 1527 →
        i ≠ 1540 → i ≠ 1541 → i ≠ 1542 → i ≠ 1543 → i ≠ 1544 → i ≠ 1545 → i ≠ 1601 →
        final.indices i = initial.indices i) ∧
      (∀ i, 34 ≤ i → i ≠ 40 → i ≠ 41 → final.registers i = initial.registers i) ∧
      ticks ≤ K*(2*NLAToomRootExecution.rootClock radix P+48*P+102)+2*NLAToomRootExecution.rootClock radix P+
        113*P+64*N+11*L+72*M+3*K+
        22*(Nat.clog 2 (C.natDegree+1)+Nat.clog 2 (D.natDegree+1)+Nat.clog 2 (C.natDegree*D.natDegree+1))+581 := by
  dsimp only
  let M := D.natDegree+1
  let L := N-D.natDegree
  let P := NLATruncatedReciprocalMachine.workCapacity M L
  let K := Nat.clog 2 (max M L)
  let qRel := frontier+4*M+2*N+2*P
  let rRel := frontier+4*M
  let newFrontier := frontier+4*M+2*N+(10+67*radix)*P
  obtain ⟨td,vd,ed,sd,pcD,qD,capD,rD,nD,frontD,mp,lp,posP,upperP,wordsQD,wordsRD,weightD,memD,metaD,regD,costD⟩ :=
    NLAPolynomialEuclideanStrongFrame.euclideanProgram_strong_frame radix N arena cRel dRel frontier hk C D hD hDegreeC
      hBeforeC hBeforeD {initial with pc := 0} rfl hCountC hCountD hArena hCRel hDRel hFrontier hCWords hDWords
  let divided := callResult radix 12 13 vd
  have first := execute_call radix 12 13 (NLAPolynomialEuclideanDivision.euclideanProgram radix) (by decide) rfl initial vd hpc td ed sd
  have oldD (i : ℕ) (hi : 1065 ≤ i) (h24 : i ≠ 1524) (h25 : i ≠ 1525) (h26 : i ≠ 1526)
      (h27 : i ≠ 1527) (h40 : i ≠ 1540) (h42 : i ≠ 1542) (h43 : i ≠ 1543) (h44 : i ≠ 1544)
      (h45 : i ≠ 1545) (h01 : i ≠ 1601) : divided.indices i = initial.indices i :=
    metaD i hi h24 h25 h26 h27 h40 h42 h43 h44 h45 h01
  have cacheC : divided.indices 1130 = C.natDegree :=
    (oldD 1130 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCachedC
  have cacheD : divided.indices 1131 = D.natDegree :=
    (oldD 1131 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCachedD
  have parityD : divided.indices 1621 = initial.indices 1621 :=
    oldD 1621 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have leadingC : word divided 36 37 = C.leadingCoeff := by
    have e : word divided 36 37 = word initial 36 37 := by
      apply Complex.ext <;> first | exact regD 36 (by decide) (by decide) (by decide) | exact regD 37 (by decide) (by decide) (by decide)
    exact e.trans hLeadingC
  have leadingD : word divided 38 39 = D.leadingCoeff := by
    have e : word divided 38 39 = word initial 38 39 := by
      apply Complex.ext <;> first | exact regD 38 (by decide) (by decide) (by decide) | exact regD 39 (by decide) (by decide) (by decide)
    exact e.trans hLeadingD
  obtain ⟨tw,vw,ew,sw,pcW,weightW,parityW,parityBound,detW,memW,metaW,regW,costW⟩ :=
    NLAPolynomialEuclideanWeight.weightProgram_correct C.natDegree D.natDegree (initial.indices 1621) hParity
      {divided with pc := 0} rfl cacheC cacheD parityD (by change word divided 36 37 ≠ 0;rw [leadingC];exact leadingCoeff_ne_zero.mpr hC)
  let weighted := callResult radix 13 14 vw
  have second := execute_call radix 13 14 NLAPolynomialEuclideanWeight.weightProgram (by decide) rfl divided vw rfl tw ew sw
  have oldW (i : ℕ) (hi : 1500 ≤ i) (h16 : i ≠ 1516) (h41 : i ≠ 1541) : weighted.indices i = divided.indices i :=
    metaW i hi h16 h41
  have countR : weighted.indices 1527 = N := (oldW 1527 (by decide) (by decide) (by decide)).trans nD
  have arenaW : weighted.indices 1600 = arena :=
    (oldW 1600 (by decide) (by decide) (by decide)).trans
      ((oldD 1600 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hArena)
  have relW : weighted.indices 1526 = rRel := (oldW 1526 (by decide) (by decide) (by decide)).trans rD
  have remainderDegree : (C%D).degree < (N : WithBot ℕ) :=
    (NLAPolynomialEuclideanDivision.euclidean_support N C D hD hDegreeC).2.trans_le (by
      have hc' : C.natDegree < N := by rw [degree_eq_natDegree hC] at hDegreeC;exact_mod_cast hDegreeC
      exact_mod_cast (by omega : D.natDegree ≤ N))
  have wordsRW (i : ℕ) (hi : i < N) : readComplex weighted.memory (arena+rRel) i = (C%D).coeff i := by
    change readComplex vw.memory _ _ = _
    rw [memW]
    exact wordsRD i hi
  obtain ⟨tt,vt,et,st,pcT,countT,boundT,degreeT,degreeCache,leadingCache,memT,metaT,regT,costT⟩ :=
    NLAPolynomialRemainderTrim.trimProgram_correct N arena rRel (C%D) remainderDegree {weighted with pc := 0} rfl countR arenaW relW wordsRW
  let final := callResult radix 14 15 vt
  have third := execute_call radix 14 15 NLAPolynomialRemainderTrim.trimProgram (by decide) rfl weighted vt rfl tt et st
  have oldT (i : ℕ) (hi : 1500 ≤ i) (h27 : i ≠ 1527) (h40 : i ≠ 1540) : final.indices i = weighted.indices i := metaT i hi h27 h40
  have memTW : final.memory = weighted.memory := memT
  have memWD : weighted.memory = divided.memory := memW
  have memFD : final.memory = divided.memory := memTW.trans memWD
  have all12 := NLAScalarTrialSelector.execute_trans _ (td+1) (tw+1) initial divided weighted first second
  have all := NLAScalarTrialSelector.execute_trans _ (td+1+(tw+1)) (tt+1) initial weighted final all12 third
  refine ⟨td+1+(tw+1)+(tt+1),final,all,rfl,?_,?_,?_,countT,boundT,?_,mp,lp,posP,upperP,degreeT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (oldT 1524 (by decide) (by decide) (by decide)).trans ((oldW 1524 (by decide) (by decide) (by decide)).trans qD)
  · exact (oldT 1525 (by decide) (by decide) (by decide)).trans ((oldW 1525 (by decide) (by decide) (by decide)).trans capD)
  · exact (oldT 1526 (by decide) (by decide) (by decide)).trans relW
  · exact (oldT 1601 (by decide) (by decide) (by decide)).trans ((oldW 1601 (by decide) (by decide) (by decide)).trans frontD)
  · intro i hi
    rw [memFD]
    exact wordsQD i hi
  · intro i hi
    rw [memTW]
    exact wordsRW i hi
  · have weightEnd : word final 32 33 = word weighted 32 33 := by
      apply Complex.ext <;> first | exact regT 32 (by decide) | exact regT 33 (by decide)
    change word weighted 32 33 = word divided 32 33*
      ((-1)^(C.natDegree*D.natDegree)*word divided 38 39^C.natDegree/word divided 36 37^D.natDegree) at weightW
    change word divided 32 33 = word initial 32 33 at weightD
    rw [leadingC,leadingD,weightD] at weightW
    exact weightEnd.trans weightW
  · exact (oldT 1516 (by decide) (by decide) (by decide)).trans parityW
  · rw [oldT 1516 (by decide) (by decide) (by decide)];exact parityBound
  · rw [oldT 1516 (by decide) (by decide) (by decide)];exact detW
  · intro x hx
    rw [memFD]
    exact memD x hx
  · intro i hi h16 h24 h25 h26 h27 h40 h41 h42 h43 h44 h45 h01
    exact (oldT i hi h27 h40).trans ((oldW i hi h16 h41).trans (oldD i (by omega) h24 h25 h26 h27 h40 h42 h43 h44 h45 h01))
  · intro i hi h40 h41
    exact (regT i (by omega)).trans ((regW i (by omega) (by omega) (by omega)).trans (regD i hi h40 h41))
  · omega

end NLAPolynomialHalfGcdDivisionSegment
end
