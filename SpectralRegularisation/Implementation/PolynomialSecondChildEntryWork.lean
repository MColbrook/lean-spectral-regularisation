module

public import SpectralRegularisation.Implementation.PolynomialSecondHighPartWork
public import SpectralRegularisation.Implementation.PolynomialSecondChildControlWork

@[expose] public section

/-! Actual shifted-pair preparation, parent routing and second recursive
call entry. Matrix-prefix multiplication and the recursive child itself
remain separate parts of the uniform controller. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialSecondChildEntry

open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAPolynomialRemainderTrim (effectiveCount)
open NLAPolynomialHalfGcdLift (highPart)

def routingAssignments : List Assignment := [
  .literal 1550 0,.add 1501 1527 1550,.add 1502 1518 1550,.add 1503 1526 1550]

def entryProgram : Program := sequence NLAPolynomialSecondHighPart.prepareProgram
  (sequence (program routingAssignments) NLAPolynomialSecondChildControl.enterProgram)

def parentValue (initial : MachineState) (frontier shift remainderCount dRel rRel cut i : ℕ) : ℕ :=
  if i = 6 then 2 else if i = 15 then cut else if i = 28 then shift else if i = 4 then frontier else
  if i = 3 then rRel else if i = 2 then dRel else if i = 1 then remainderCount else initial.indices (1500+i)

theorem entryProgram_length : entryProgram.length = 297 := by
  simp [entryProgram,NLAPolynomialFirstReturn.sequence_length,program_length,routingAssignments,
    NLAPolynomialSecondHighPart.prepareProgram_length,NLAPolynomialSecondChildControl.enterProgram_length]

theorem routingAssignments_values (s : MachineState) :
    (run routingAssignments s).indices 1501 = s.indices 1527 ∧
    (run routingAssignments s).indices 1502 = s.indices 1518 ∧
    (run routingAssignments s).indices 1503 = s.indices 1526 ∧
    (run routingAssignments s).indices 1550 = 0 := by
  simp [run,applyAssignment,value,destination,routingAssignments]

theorem routingAssignments_frame (s : MachineState) (i : ℕ)
    (h1 : i ≠ 1501) (h2 : i ≠ 1502) (h3 : i ≠ 1503) (h50 : i ≠ 1550) :
    (run routingAssignments s).indices i = s.indices i := by
  apply run_index_outside
  simpa [routingAssignments,destination] using And.intro h50 ⟨h1,h2,h3⟩

theorem cached_parent_value (initial prepared : MachineState) (frontier shift remainderCount dRel rRel cut : ℕ)
    (hWork : prepared.indices 1504 = frontier) (hShift : prepared.indices 1528 = shift)
    (hCount : prepared.indices 1527 = remainderCount) (hDRel : prepared.indices 1518 = dRel)
    (hRRel : prepared.indices 1526 = rRel) (hCut : prepared.indices 1283 = cut)
    (hFrame : ∀ i < 31, i ≠ 4 → i ≠ 28 → prepared.indices (1500+i) = initial.indices (1500+i))
    (i : ℕ) (hi : i < 31) :
    (if i = 6 then 2 else (NLAPolynomialFirstChildControl.cached (run routingAssignments prepared)).indices (1500+i)) =
      parentValue initial frontier shift remainderCount dRel rRel cut i := by
  have frameAt (j : ℕ) (hLow : 1500 ≤ j) (hHigh : j < 1531) (h4 : j ≠ 1504) (h28 : j ≠ 1528) :
      prepared.indices j = initial.indices j := by
    have index : 1500+(j-1500) = j := by omega
    simpa only [index] using hFrame (j-1500) (by omega) (by omega) (by omega)
  have dRelOld : dRel = initial.indices 1518 := hDRel.symm.trans (frameAt 1518 (by decide) (by decide) (by decide) (by decide))
  have rRelOld : rRel = initial.indices 1526 := hRRel.symm.trans (frameAt 1526 (by decide) (by decide) (by decide) (by decide))
  have countOld : remainderCount = initial.indices 1527 := hCount.symm.trans (frameAt 1527 (by decide) (by decide) (by decide) (by decide))
  interval_cases i <;>
    simp [parentValue,NLAPolynomialFirstChildControl.cached,run,applyAssignment,value,destination,
      routingAssignments,hWork,hShift,hCount,hDRel,hRRel,hCut,dRelOld,rRelOld,countOld]
  all_goals apply frameAt <;> omega

theorem entryProgram_correct (cut arena dRel rRel frontier : ℕ) (D R : Polynomial ℂ)
    (hD : D ≠ 0) (hRem : R.degree < D.degree) (hLower : cut ≤ D.natDegree)
    (hBeforeD : dRel+2*(D.natDegree+1) ≤ frontier)
    (hBeforeR : rRel+2*effectiveCount R ≤ frontier)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hCut : initial.indices 1515 = cut) (hDegreeD : initial.indices 1512 = D.natDegree)
    (hCountD : initial.indices 1514 = D.natDegree+1) (hCountR : initial.indices 1527 = effectiveCount R)
    (hArena : initial.indices 1600 = arena) (hDRel : initial.indices 1518 = dRel)
    (hRRel : initial.indices 1526 = rRel) (hFrontier : initial.indices 1601 = frontier)
    (hDWords : ∀ i < D.natDegree+1, readComplex initial.memory (arena+dRel) i = D.coeff i)
    (hRWords : ∀ i < effectiveCount R, readComplex initial.memory (arena+rRel) i = R.coeff i) :
    let shift := 2*cut-D.natDegree
    let N := D.natDegree+1-shift
    let M := effectiveCount R-shift
    (arena+frontier+2*(N+M) ≤ initial.indices 1605+initial.indices 1590 ∨
      initial.indices 1605+initial.indices 1590+39 ≤ arena+frontier) →
    ∃ ticks final, execute entryProgram ticks initial = some final ∧ Halted entryProgram final ∧ final.pc = 296 ∧
      final.indices 1500 = N ∧ final.indices 1501 = M ∧ final.indices 1502 = frontier ∧
      final.indices 1503 = frontier+2*N ∧ final.indices 1504 = frontier+2*(N+M) ∧
      final.indices 1601 = frontier+2*(N+M) ∧
      (∀ i, 5 ≤ i → i < 31 → final.indices (1500+i) = 0) ∧
      final.indices 1590 = initial.indices 1590+39 ∧
      highPart shift D ≠ 0 ∧ M ≤ N ∧
      (highPart shift R).natDegree ≤ (highPart shift D).natDegree ∧
      (highPart shift D).degree < (N : WithBot ℕ) ∧ (highPart shift R).degree < (M : WithBot ℕ) ∧
      (∀ i < N, readComplex final.memory (arena+frontier) i = (highPart shift D).coeff i) ∧
      (∀ i < M, readComplex final.memory (arena+frontier+2*N) i = (highPart shift R).coeff i) ∧
      (∀ i < 31, final.memory (initial.indices 1605+initial.indices 1590+i) =
        (parentValue initial frontier shift (effectiveCount R) dRel rRel cut i : ℝ)) ∧
      (∀ i < 8, final.memory (initial.indices 1605+initial.indices 1590+31+i) = initial.registers (32+i)) ∧
      (∀ x, (x < arena+frontier ∨ arena+frontier+2*(N+M) ≤ x) →
        (x < initial.indices 1605+initial.indices 1590 ∨ initial.indices 1605+initial.indices 1590+39 ≤ x) →
        final.memory x = initial.memory x) ∧
      (∀ i, 1600 ≤ i → i ≠ 1601 → i ≠ 1606 → i ≠ 1610 → i ≠ 1611 → i ≠ 1612 →
        i ≠ 1613 → i ≠ 1614 → i ≠ 1616 → i ≠ 1660 → i ≠ 1661 → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 11*(N+M)+276 := by
  dsimp only
  intro hStackSeparate
  let shift := 2*cut-D.natDegree
  let N := D.natDegree+1-shift
  let M := effectiveCount R-shift
  obtain ⟨tp,u,ep,sp,pcP,nP,mP,cutP,shiftP,workP,frontP,nonzeroP,posP,orderP,natOrderP,
    degreeDP,degreeRP,coeffDP,coeffRP,memP,ixP,regP,costP⟩ :=
    NLAPolynomialSecondHighPart.prepareProgram_correct cut arena dRel rRel frontier D R hD hRem hLower
      hBeforeD hBeforeR initial hpc hCut hDegreeD hCountD hCountR hArena hDRel hRRel hFrontier hDWords hRWords
  have oldFrame (i : ℕ) (hi : i < 31) (h4 : i ≠ 4) (h28 : i ≠ 28) :
      u.indices (1500+i) = initial.indices (1500+i) :=
    ixP _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have countU : u.indices 1527 = effectiveCount R :=
    (ixP 1527 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCountR
  have dRelU : u.indices 1518 = dRel :=
    (ixP 1518 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hDRel
  have rRelU : u.indices 1526 = rRel :=
    (ixP 1526 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hRRel
  have baseU : u.indices 1605 = initial.indices 1605 :=
    ixP 1605 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have cursorU : u.indices 1590 = initial.indices 1590 :=
    ixP 1590 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let routed := run routingAssignments {u with pc := 0}
  have routeFrame (i : ℕ) (h1 : i ≠ 1501) (h2 : i ≠ 1502) (h3 : i ≠ 1503) (h50 : i ≠ 1550) :
      routed.indices i = u.indices i := routingAssignments_frame {u with pc := 0} i h1 h2 h3 h50
  have nR : routed.indices 1305 = N := (routeFrame 1305 (by decide) (by decide) (by decide) (by decide)).trans nP
  have mR : routed.indices 1284 = M := (routeFrame 1284 (by decide) (by decide) (by decide) (by decide)).trans mP
  have workR : routed.indices 1504 = frontier := (routeFrame 1504 (by decide) (by decide) (by decide) (by decide)).trans workP
  have frontR : routed.indices 1601 = frontier+2*(N+M) := (routeFrame 1601 (by decide) (by decide) (by decide) (by decide)).trans frontP
  have baseR : routed.indices 1605 = initial.indices 1605 := (routeFrame 1605 (by decide) (by decide) (by decide) (by decide)).trans baseU
  have cursorR : routed.indices 1590 = initial.indices 1590 := (routeFrame 1590 (by decide) (by decide) (by decide) (by decide)).trans cursorU
  obtain ⟨v,ev,sv,pcV,nV,mV,fV,gV,wV,zeroV,cursorV,naturalsV,scalarsV,memV,ixV,regV⟩ :=
    NLAPolynomialSecondChildControl.enterProgram_correct {routed with pc := 0} rfl
  obtain ⟨er,sr,pcR⟩ := program_correct routingAssignments {u with pc := 0} rfl
  have tail := sequence_execute (program routingAssignments) NLAPolynomialSecondChildControl.enterProgram 4 215
    {u with pc := 0} routed v er sr ev sv
  have whole := sequence_execute NLAPolynomialSecondHighPart.prepareProgram
    (sequence (program routingAssignments) NLAPolynomialSecondChildControl.enterProgram) tp (4+1+215)
    initial u (relocateState (program routingAssignments).length v) ep sp tail.1 tail.2
  have stackFrame (x : ℕ) (hx : x < initial.indices 1605+initial.indices 1590 ∨
      initial.indices 1605+initial.indices 1590+39 ≤ x) : v.memory x = u.memory x := by
    have h := memV x (by simpa only [baseR,cursorR] using hx)
    simpa only [routed,run_memory] using h
  have childFrame (x : ℕ) (hx : arena+frontier ≤ x) (hy : x < arena+frontier+2*(N+M)) :
      v.memory x = u.memory x := by
    apply stackFrame
    rcases hStackSeparate with h|h
    · left;omega
    · right;omega
  refine ⟨tp+1+(4+1+215),_,whole.1,whole.2,?_,nV.trans nR,mV.trans mR,fV.trans workR,?_,?_,?_,zeroV,
    ?_,nonzeroP,orderP,natOrderP,degreeDP,degreeRP,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · simp [relocateState,pcV,program_length,routingAssignments,NLAPolynomialSecondHighPart.prepareProgram_length]
  · change v.indices 1503 = frontier+2*N
    simpa only [workR,nR,Nat.mul_comm] using gV
  · change v.indices 1504 = frontier+2*(N+M)
    simpa only [workR,nR,mR,Nat.mul_comm] using wV
  · exact (ixV 1601 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans frontR
  · change v.indices 1590 = initial.indices 1590+39
    simpa only [cursorR] using cursorV
  · intro i hi
    have re := childFrame (arena+frontier+2*i) (by omega) (by omega)
    have im := childFrame (arena+frontier+2*i+1) (by omega) (by omega)
    have words : readComplex v.memory (arena+frontier) i = readComplex u.memory (arena+frontier) i := Complex.ext re im
    exact words.trans (coeffDP i hi)
  · intro i hi
    have re := childFrame (arena+frontier+2*N+2*i) (by omega) (by omega)
    have im := childFrame (arena+frontier+2*N+2*i+1) (by omega) (by omega)
    have words : readComplex v.memory (arena+frontier+2*N) i = readComplex u.memory (arena+frontier+2*N) i := Complex.ext re im
    exact words.trans (coeffRP i hi)
  · intro i hi
    change v.memory (initial.indices 1605+initial.indices 1590+i) =
      (parentValue initial frontier shift (effectiveCount R) dRel rRel cut i : ℝ)
    have words := naturalsV i hi
    have values := cached_parent_value initial {u with pc := 0} frontier shift (effectiveCount R) dRel rRel cut
      workP shiftP countU dRelU rRelU cutP oldFrame i hi
    change (if i = 6 then 2 else (NLAPolynomialFirstChildControl.cached routed).indices (1500+i)) = _ at values
    simp only [baseR,cursorR] at words
    change v.memory (initial.indices 1605+initial.indices 1590+i) =
      (if i = 6 then 2 else ((NLAPolynomialFirstChildControl.cached routed).indices (1500+i) : ℝ)) at words
    by_cases h6 : i = 6
    · simpa [h6,parentValue] using words
    · simp only [h6,ite_false] at values words
      rw [values] at words
      exact words
  · intro i hi
    change v.memory (initial.indices 1605+initial.indices 1590+31+i) = initial.registers (32+i)
    have h := scalarsV i hi
    have scalarR : routed.registers (32+i) = initial.registers (32+i) :=
      (congrFun (run_reals routingAssignments {u with pc := 0}) (32+i)).trans (regP (32+i) (by omega))
    simpa only [baseR,cursorR,scalarR] using h
  · intro x hx hy
    exact (stackFrame x hy).trans (memP x hx)
  · intro i hi h1 h6 h10 h11 h12 h13 h14 h16 h60 h61
    exact (ixV i hi h6 h10 h11 h12 h13 h14 h16 h60 h61).trans
      ((routeFrame i (by omega) (by omega) (by omega) (by omega)).trans
        (ixP i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1))
  · intro i hi
    exact (regV i hi).trans ((congrFun (run_reals routingAssignments {u with pc := 0}) i).trans (regP i (by omega)))

theorem entryProgram_in_caller (before after : Program) (stop : Instruction) (cut arena dRel rRel frontier : ℕ) (D R : Polynomial ℂ)
    (hD : D ≠ 0) (hRem : R.degree < D.degree) (hLower : cut ≤ D.natDegree)
    (hBeforeD : dRel+2*(D.natDegree+1) ≤ frontier)
    (hBeforeR : rRel+2*effectiveCount R ≤ frontier)
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hCut : initial.indices 1515 = cut) (hDegreeD : initial.indices 1512 = D.natDegree)
    (hCountD : initial.indices 1514 = D.natDegree+1) (hCountR : initial.indices 1527 = effectiveCount R)
    (hArena : initial.indices 1600 = arena) (hDRel : initial.indices 1518 = dRel)
    (hRRel : initial.indices 1526 = rRel) (hFrontier : initial.indices 1601 = frontier)
    (hDWords : ∀ i < D.natDegree+1, readComplex initial.memory (arena+dRel) i = D.coeff i)
    (hRWords : ∀ i < effectiveCount R, readComplex initial.memory (arena+rRel) i = R.coeff i) :
    let shift := 2*cut-D.natDegree
    let N := D.natDegree+1-shift
    let M := effectiveCount R-shift
    (arena+frontier+2*(N+M) ≤ initial.indices 1605+initial.indices 1590 ∨
      initial.indices 1605+initial.indices 1590+39 ≤ arena+frontier) →
    ∃ ticks final, execute (embedProgram before entryProgram after stop) ticks initial = some final ∧
      (embedProgram before entryProgram after stop)[final.pc]? = some stop ∧ final.pc = before.length+296 ∧
      final.indices 1500 = N ∧ final.indices 1501 = M ∧ final.indices 1502 = frontier ∧
      final.indices 1503 = frontier+2*N ∧ final.indices 1504 = frontier+2*(N+M) ∧
      final.indices 1601 = frontier+2*(N+M) ∧
      (∀ i, 5 ≤ i → i < 31 → final.indices (1500+i) = 0) ∧
      final.indices 1590 = initial.indices 1590+39 ∧
      highPart shift D ≠ 0 ∧ M ≤ N ∧
      (highPart shift R).natDegree ≤ (highPart shift D).natDegree ∧
      (highPart shift D).degree < (N : WithBot ℕ) ∧ (highPart shift R).degree < (M : WithBot ℕ) ∧
      (∀ i < N, readComplex final.memory (arena+frontier) i = (highPart shift D).coeff i) ∧
      (∀ i < M, readComplex final.memory (arena+frontier+2*N) i = (highPart shift R).coeff i) ∧
      (∀ i < 31, final.memory (initial.indices 1605+initial.indices 1590+i) =
        (parentValue initial frontier shift (effectiveCount R) dRel rRel cut i : ℝ)) ∧
      (∀ i < 8, final.memory (initial.indices 1605+initial.indices 1590+31+i) = initial.registers (32+i)) ∧
      (∀ x, (x < arena+frontier ∨ arena+frontier+2*(N+M) ≤ x) →
        (x < initial.indices 1605+initial.indices 1590 ∨ initial.indices 1605+initial.indices 1590+39 ≤ x) →
        final.memory x = initial.memory x) ∧
      (∀ i, 1600 ≤ i → i ≠ 1601 → i ≠ 1606 → i ≠ 1610 → i ≠ 1611 → i ≠ 1612 →
        i ≠ 1613 → i ≠ 1614 → i ≠ 1616 → i ≠ 1660 → i ≠ 1661 → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 11*(N+M)+276 := by
  dsimp only
  intro hStackSeparate
  have h := entryProgram_correct cut arena dRel rRel frontier D R hD hRem hLower hBeforeD hBeforeR
    {initial with pc := 0} rfl hCut hDegreeD hCountD hCountR hArena hDRel hRRel hFrontier hDWords hRWords
  dsimp only at h
  obtain ⟨ticks,final,hRun,hHalt,hPc,hRest⟩ := h hStackSeparate
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before entryProgram after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before entryProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hRest⟩

theorem old_arena_memory (initial final : MachineState) (arena frontier N M : ℕ)
    (hFrame : ∀ x, (x < arena+frontier ∨ arena+frontier+2*(N+M) ≤ x) →
      (x < initial.indices 1605+initial.indices 1590 ∨ initial.indices 1605+initial.indices 1590+39 ≤ x) →
      final.memory x = initial.memory x)
    (hSeparate : arena+frontier+2*(N+M) ≤ initial.indices 1605+initial.indices 1590 ∨
      initial.indices 1605+initial.indices 1590+39 ≤ arena) :
    ∀ x, arena ≤ x → x < arena+frontier → final.memory x = initial.memory x := by
  intro x hLower hUpper
  apply hFrame x (Or.inl hUpper)
  rcases hSeparate with h|h
  · left;omega
  · right;omega

end NLAPolynomialSecondChildEntry
end
