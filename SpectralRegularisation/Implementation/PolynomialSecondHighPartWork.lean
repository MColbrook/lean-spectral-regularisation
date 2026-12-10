module

public import SpectralRegularisation.Implementation.PolynomialRemainderTrimWork
public import SpectralRegularisation.Implementation.PolynomialHighPartMachineWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdLeadingWork

@[expose] public section

/-! Actual shifted high-part preparation for the second HGCD child.
The zero-aware remainder count is read from the preceding executed scan.
All high parts and the relative allocator advance are ordinary operations. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialSecondHighPart

open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAPolynomialHighPartMachine (highPartProgram)
open NLAPolynomialRemainderTrim (effectiveCount effectiveCount_degree effectiveCount_le)
open NLAPolynomialHalfGcdLift (highPart)

def firstAssignments : List Assignment := [
  .literal 1550 0,.literal 1551 2,.mul 1528 1515 1551,.sub 1528 1528 1512,
  .add 1280 1514 1550,.add 1283 1528 1550,.add 1281 1600 1518,.add 1282 1600 1601]
def secondAssignments : List Assignment := [
  .add 1305 1284 1550,.add 1280 1527 1550,.add 1281 1600 1526,
  .mul 1552 1305 1551,.add 1282 1600 1601,.add 1282 1282 1552]
def finishAssignments : List Assignment := [
  .add 1504 1601 1550,.add 1552 1305 1284,.mul 1552 1552 1551,
  .add 1601 1601 1552,.add 1283 1515 1550]
def firstProgram : Program := sequence (program firstAssignments) highPartProgram
def secondProgram : Program := sequence (program secondAssignments) (sequence highPartProgram (program finishAssignments))
def prepareProgram : Program := sequence firstProgram secondProgram

theorem prepareProgram_length : prepareProgram.length = 76 := by
  simp [prepareProgram,firstProgram,secondProgram,NLAPolynomialFirstReturn.sequence_length,program_length,
    firstAssignments,secondAssignments,finishAssignments,NLAPolynomialHighPartMachine.highPartProgram_length]

theorem firstAssignments_values (s : MachineState) :
    (run firstAssignments s).indices 1280 = s.indices 1514 ∧
    (run firstAssignments s).indices 1283 = 2*s.indices 1515-s.indices 1512 ∧
    (run firstAssignments s).indices 1281 = s.indices 1600+s.indices 1518 ∧
    (run firstAssignments s).indices 1282 = s.indices 1600+s.indices 1601 ∧
    (run firstAssignments s).indices 1528 = 2*s.indices 1515-s.indices 1512 ∧
    (run firstAssignments s).indices 1550 = 0 ∧ (run firstAssignments s).indices 1551 = 2 := by
  simp [run,applyAssignment,value,destination,firstAssignments,Nat.mul_comm]

theorem firstAssignments_frame (s : MachineState) (i : ℕ) (hi : 1500 ≤ i)
    (h28 : i ≠ 1528) (h50 : i ≠ 1550) (h51 : i ≠ 1551) :
    (run firstAssignments s).indices i = s.indices i := by
  apply run_index_outside
  simp [firstAssignments,destination]
  omega

theorem secondAssignments_values (s : MachineState) (hZero : s.indices 1550 = 0) (hTwo : s.indices 1551 = 2) :
    (run secondAssignments s).indices 1305 = s.indices 1284 ∧
    (run secondAssignments s).indices 1280 = s.indices 1527 ∧
    (run secondAssignments s).indices 1281 = s.indices 1600+s.indices 1526 ∧
    (run secondAssignments s).indices 1282 = s.indices 1600+s.indices 1601+2*s.indices 1284 := by
  simp [run,applyAssignment,value,destination,secondAssignments,hZero,hTwo,Nat.mul_comm]

theorem secondAssignments_frame (s : MachineState) (i : ℕ) (hi : 1500 ≤ i) (h52 : i ≠ 1552) :
    (run secondAssignments s).indices i = s.indices i := by
  apply run_index_outside
  simp [secondAssignments,destination]
  omega

theorem secondAssignments_shift (s : MachineState) :
    (run secondAssignments s).indices 1283 = s.indices 1283 := by
  apply run_index_outside
  simp [secondAssignments,destination]

theorem finishAssignments_values (s : MachineState) (hZero : s.indices 1550 = 0) (hTwo : s.indices 1551 = 2) :
    (run finishAssignments s).indices 1504 = s.indices 1601 ∧
    (run finishAssignments s).indices 1601 = s.indices 1601+2*(s.indices 1305+s.indices 1284) ∧
    (run finishAssignments s).indices 1283 = s.indices 1515 := by
  simp [run,applyAssignment,value,destination,finishAssignments,hZero,hTwo,Nat.mul_comm]

theorem finishAssignments_frame (s : MachineState) (i : ℕ) (hi : 1500 ≤ i)
    (h4 : i ≠ 1504) (h52 : i ≠ 1552) (h1 : i ≠ 1601) :
    (run finishAssignments s).indices i = s.indices i := by
  apply run_index_outside
  simp [finishAssignments,destination]
  omega

theorem second_child_domains (cut : ℕ) (D R : Polynomial ℂ) (hD : D ≠ 0)
    (hRem : R.degree < D.degree) (hLower : cut ≤ D.natDegree) :
    let shift := 2*cut-D.natDegree
    highPart shift D ≠ 0 ∧ 0 < D.natDegree+1-shift ∧
      effectiveCount R-shift ≤ D.natDegree+1-shift ∧
      (highPart shift R).natDegree ≤ (highPart shift D).natDegree := by
  dsimp only
  have hShift : 2*cut-D.natDegree ≤ D.natDegree := by omega
  have hCount : effectiveCount R ≤ D.natDegree :=
    effectiveCount_le R D.natDegree (by simpa only [degree_eq_natDegree hD] using hRem)
  have hOrder : R.natDegree ≤ D.natDegree := by
    by_cases hR : R = 0
    · simp [hR]
    · rw [degree_eq_natDegree hR,degree_eq_natDegree hD] at hRem
      have hlt : R.natDegree < D.natDegree := by exact_mod_cast hRem
      omega
  exact ⟨NLAPolynomialHalfGcdLeading.highPart_ne_zero _ D hD hShift,by omega,by omega,
    by simpa only [NLAPolynomialHalfGcdBounds.highPart_natDegree] using Nat.sub_le_sub_right hOrder (2*cut-D.natDegree)⟩

theorem firstProgram_correct (cut arena dRel frontier : ℕ) (D : Polynomial ℂ)
    (hBefore : dRel+2*(D.natDegree+1) ≤ frontier)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hCut : initial.indices 1515 = cut) (hDegree : initial.indices 1512 = D.natDegree)
    (hCount : initial.indices 1514 = D.natDegree+1) (hArena : initial.indices 1600 = arena)
    (hRel : initial.indices 1518 = dRel) (hFrontier : initial.indices 1601 = frontier)
    (hWords : ∀ i < D.natDegree+1, readComplex initial.memory (arena+dRel) i = D.coeff i) :
    let shift := 2*cut-D.natDegree
    let N := D.natDegree+1-shift
    ∃ ticks final, execute firstProgram ticks initial = some final ∧ Halted firstProgram final ∧ final.pc = 35 ∧
      final.indices 1284 = N ∧ final.indices 1283 = shift ∧ final.indices 1528 = shift ∧
      final.indices 1550 = 0 ∧ final.indices 1551 = 2 ∧
      (highPart shift D).degree < (N : WithBot ℕ) ∧
      (∀ i < N, readComplex final.memory (arena+frontier) i = (highPart shift D).coeff i) ∧
      (∀ x, x < arena+frontier ∨ arena+frontier+2*N ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → i ≠ 1528 → i ≠ 1550 → i ≠ 1551 → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 11*N+25 := by
  dsimp only
  let shift := 2*cut-D.natDegree
  let ready := run firstAssignments initial
  obtain ⟨nA,lA,srcA,dstA,shiftA,zeroA,twoA⟩ := firstAssignments_values initial
  have degreeD : D.degree < ((D.natDegree+1 : ℕ) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self D.natDegree)
  have countReady : ready.indices 1280 = D.natDegree+1 := nA.trans hCount
  have shiftReady : ready.indices 1283 = shift := lA.trans (by rw [hCut,hDegree])
  have sourceReady : ready.indices 1281 = arena+dRel := srcA.trans (by rw [hArena,hRel])
  have destReady : ready.indices 1282 = arena+frontier := dstA.trans (by rw [hArena,hFrontier])
  obtain ⟨th,v,eh,sh,pcH,countH,count0H,degreeH,coeffH,originalH,memH,ixH,regH,costH⟩ :=
    NLAPolynomialHighPartMachine.highPartProgram_correct (D.natDegree+1) shift (arena+dRel) (arena+frontier) D
      degreeD (by omega) {ready with pc := 0} rfl countReady shiftReady sourceReady destReady
      (by intro i hi;change readComplex ready.memory (arena+dRel) i = _;rw [run_memory];exact hWords i hi)
  obtain ⟨ea,sa,pcA⟩ := program_correct firstAssignments initial hpc
  have whole := sequence_execute (program firstAssignments) highPartProgram 8 th initial ready v ea sa eh sh
  refine ⟨8+1+th,_,whole.1,whole.2,?_,countH,?_,?_,?_,?_,degreeH,coeffH,?_,?_,?_,by omega⟩
  · simp [relocateState,program_length,firstAssignments,pcH]
  · exact (ixH 1283 (by decide) (by decide) (by decide) (by decide) (by decide)).trans shiftReady
  · exact (ixH 1528 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (shiftA.trans (by rw [hCut,hDegree]))
  · exact (ixH 1550 (by decide) (by decide) (by decide) (by decide) (by decide)).trans zeroA
  · exact (ixH 1551 (by decide) (by decide) (by decide) (by decide) (by decide)).trans twoA
  · intro x hx
    simpa [relocateState,ready,run_memory] using memH x hx
  · intro i hi h28 h50 h51
    exact (ixH i (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (firstAssignments_frame initial i hi h28 h50 h51)
  · intro i hi
    exact (regH i hi).trans (congrFun (run_reals firstAssignments initial) i)

theorem secondProgram_correct (N firstN shift cut arena rRel frontier : ℕ) (R : Polynomial ℂ)
    (hDegree : R.degree < (N : WithBot ℕ)) (hBefore : rRel+2*N ≤ frontier)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hCount : initial.indices 1527 = N) (hFirst : initial.indices 1284 = firstN)
    (hShift : initial.indices 1283 = shift) (hCut : initial.indices 1515 = cut)
    (hArena : initial.indices 1600 = arena) (hRel : initial.indices 1526 = rRel)
    (hFrontier : initial.indices 1601 = frontier) (hZero : initial.indices 1550 = 0)
    (hTwo : initial.indices 1551 = 2)
    (hWords : ∀ i < N, readComplex initial.memory (arena+rRel) i = R.coeff i) :
    let M := N-shift
    ∃ ticks final, execute secondProgram ticks initial = some final ∧ Halted secondProgram final ∧ final.pc = 39 ∧
      final.indices 1305 = firstN ∧ final.indices 1284 = M ∧ final.indices 1283 = cut ∧
      final.indices 1504 = frontier ∧ final.indices 1601 = frontier+2*(firstN+M) ∧
      (highPart shift R).degree < (M : WithBot ℕ) ∧
      (∀ i < M, readComplex final.memory (arena+frontier+2*firstN) i = (highPart shift R).coeff i) ∧
      (∀ x, x < arena+frontier+2*firstN ∨ arena+frontier+2*firstN+2*M ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → i ≠ 1504 → i ≠ 1552 → i ≠ 1601 → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 11*M+29 := by
  dsimp only
  let ready := run secondAssignments initial
  obtain ⟨firstA,nA,srcA,dstA⟩ := secondAssignments_values initial hZero hTwo
  have countReady : ready.indices 1280 = N := nA.trans hCount
  have shiftReady : ready.indices 1283 = shift := (secondAssignments_shift initial).trans hShift
  have sourceReady : ready.indices 1281 = arena+rRel := srcA.trans (by rw [hArena,hRel])
  have destReady : ready.indices 1282 = arena+frontier+2*firstN := dstA.trans (by rw [hArena,hFrontier,hFirst])
  obtain ⟨th,v,eh,sh,pcH,countH,count0H,degreeH,coeffH,originalH,memH,ixH,regH,costH⟩ :=
    NLAPolynomialHighPartMachine.highPartProgram_correct N shift (arena+rRel) (arena+frontier+2*firstN) R
      hDegree (by omega) {ready with pc := 0} rfl countReady shiftReady sourceReady destReady
      (by intro i hi;change readComplex ready.memory (arena+rRel) i = _;rw [run_memory];exact hWords i hi)
  have highFrame (i : ℕ) (hi : 1500 ≤ i) (h52 : i ≠ 1552) : v.indices i = initial.indices i :=
    (ixH i (by omega) (by omega) (by omega) (by omega) (by omega)).trans (secondAssignments_frame initial i hi h52)
  have firstV : v.indices 1305 = firstN :=
    (ixH 1305 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (firstA.trans hFirst)
  have frontV : v.indices 1601 = frontier := (highFrame 1601 (by decide) (by decide)).trans hFrontier
  have cutV : v.indices 1515 = cut := (highFrame 1515 (by decide) (by decide)).trans hCut
  have zeroV : v.indices 1550 = 0 := (highFrame 1550 (by decide) (by decide)).trans hZero
  have twoV : v.indices 1551 = 2 := (highFrame 1551 (by decide) (by decide)).trans hTwo
  let result := run finishAssignments {v with pc := 0}
  obtain ⟨workF,frontF,cutF⟩ := finishAssignments_values {v with pc := 0} zeroV twoV
  have nResult : result.indices 1305 = firstN :=
    (run_index_outside finishAssignments {v with pc := 0} 1305 (by simp [finishAssignments,destination])).trans firstV
  have mResult : result.indices 1284 = N-shift :=
    (run_index_outside finishAssignments {v with pc := 0} 1284 (by simp [finishAssignments,destination])).trans countH
  obtain ⟨ef,sf,pcF⟩ := program_correct finishAssignments {v with pc := 0} rfl
  obtain ⟨ea,sa,pcA⟩ := program_correct secondAssignments initial hpc
  have lastStage := sequence_execute highPartProgram (program finishAssignments) th 5
    {ready with pc := 0} v result eh sh ef sf
  have whole := sequence_execute (program secondAssignments) (sequence highPartProgram (program finishAssignments))
    6 (th+1+5) initial ready (relocateState highPartProgram.length result) ea sa lastStage.1 lastStage.2
  refine ⟨6+1+(th+1+5),_,whole.1,whole.2,?_,nResult,mResult,?_,?_,?_,degreeH,?_,?_,?_,?_,by omega⟩
  · simp [relocateState,result,run_pc,program_length,secondAssignments,finishAssignments,
      NLAPolynomialHighPartMachine.highPartProgram_length]
  · exact cutF.trans cutV
  · exact workF.trans frontV
  · change result.indices 1601 = frontier+2*(firstN+(N-shift))
    simpa only [frontV,firstV,countH] using frontF
  · intro i hi
    simpa [relocateState,result,run_memory] using coeffH i hi
  · intro x hx
    simpa [relocateState,result,run_memory,ready] using memH x hx
  · intro i hi h4 h52 h1
    change result.indices i = initial.indices i
    rw [finishAssignments_frame _ i hi h4 h52 h1]
    exact highFrame i hi h52
  · intro i hi
    change result.registers i = initial.registers i
    rw [run_reals]
    exact (regH i hi).trans (congrFun (run_reals secondAssignments initial) i)

theorem prepareProgram_correct (cut arena dRel rRel frontier : ℕ) (D R : Polynomial ℂ)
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
    ∃ ticks final, execute prepareProgram ticks initial = some final ∧ Halted prepareProgram final ∧ final.pc = 75 ∧
      final.indices 1305 = N ∧ final.indices 1284 = M ∧ final.indices 1283 = cut ∧
      final.indices 1528 = shift ∧ final.indices 1504 = frontier ∧ final.indices 1601 = frontier+2*(N+M) ∧
      highPart shift D ≠ 0 ∧ 0 < N ∧ M ≤ N ∧
      (highPart shift R).natDegree ≤ (highPart shift D).natDegree ∧
      (highPart shift D).degree < (N : WithBot ℕ) ∧ (highPart shift R).degree < (M : WithBot ℕ) ∧
      (∀ i < N, readComplex final.memory (arena+frontier) i = (highPart shift D).coeff i) ∧
      (∀ i < M, readComplex final.memory (arena+frontier+2*N) i = (highPart shift R).coeff i) ∧
      (∀ x, x < arena+frontier ∨ arena+frontier+2*(N+M) ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → i ≠ 1504 → i ≠ 1528 → i ≠ 1550 → i ≠ 1551 → i ≠ 1552 → i ≠ 1601 →
        final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 11*(N+M)+55 := by
  dsimp only
  let shift := 2*cut-D.natDegree
  let N := D.natDegree+1-shift
  let M := effectiveCount R-shift
  obtain ⟨tf,u,ef,sf,pcF,nF,lF,shiftF,zeroF,twoF,degreeF,coeffF,memF,ixF,regF,costF⟩ :=
    firstProgram_correct cut arena dRel frontier D hBeforeD initial hpc hCut hDegreeD hCountD hArena hDRel hFrontier hDWords
  have preserveR : ∀ i < effectiveCount R, readComplex u.memory (arena+rRel) i = R.coeff i := by
    intro i hi
    have re : u.memory (arena+rRel+2*i) = initial.memory (arena+rRel+2*i) := memF _ (Or.inl (by omega))
    have im : u.memory (arena+rRel+2*i+1) = initial.memory (arena+rRel+2*i+1) := memF _ (Or.inl (by omega))
    have words : readComplex u.memory (arena+rRel) i = readComplex initial.memory (arena+rRel) i := Complex.ext re im
    exact words.trans (hRWords i hi)
  obtain ⟨ts,v,es,ss,pcS,nS,mS,cutS,workS,frontS,degreeS,coeffS,memS,ixS,regS,costS⟩ :=
    secondProgram_correct (effectiveCount R) N shift cut arena rRel frontier R (effectiveCount_degree R) hBeforeR
      {u with pc := 0} rfl
      ((ixF 1527 (by decide) (by decide) (by decide) (by decide)).trans hCountR) nF lF
      ((ixF 1515 (by decide) (by decide) (by decide) (by decide)).trans hCut)
      ((ixF 1600 (by decide) (by decide) (by decide) (by decide)).trans hArena)
      ((ixF 1526 (by decide) (by decide) (by decide) (by decide)).trans hRRel)
      ((ixF 1601 (by decide) (by decide) (by decide) (by decide)).trans hFrontier)
      zeroF twoF preserveR
  have domains := second_child_domains cut D R hD hRem hLower
  dsimp only at domains
  have whole := sequence_execute firstProgram secondProgram tf ts initial u v ef sf es ss
  refine ⟨tf+1+ts,_,whole.1,whole.2,?_,nS,mS,cutS,?_,workS,frontS,
    domains.1,domains.2.1,domains.2.2.1,domains.2.2.2,degreeF,degreeS,?_,coeffS,?_,?_,?_,by omega⟩
  · simp [relocateState,pcS,firstProgram,NLAPolynomialFirstReturn.sequence_length,program_length,
      firstAssignments,NLAPolynomialHighPartMachine.highPartProgram_length]
  · exact (ixS 1528 (by decide) (by decide) (by decide) (by decide)).trans shiftF
  · intro i hi
    have re : v.memory (arena+frontier+2*i) = u.memory (arena+frontier+2*i) := memS _ (Or.inl (by omega))
    have im : v.memory (arena+frontier+2*i+1) = u.memory (arena+frontier+2*i+1) := memS _ (Or.inl (by omega))
    have words : readComplex v.memory (arena+frontier) i = readComplex u.memory (arena+frontier) i := Complex.ext re im
    exact words.trans (coeffF i hi)
  · intro x hx
    have hFirst : x < arena+frontier ∨ arena+frontier+2*N ≤ x := by rcases hx with h|h <;> omega
    have hSecond : x < arena+frontier+2*N ∨ arena+frontier+2*N+2*M ≤ x := by rcases hx with h|h <;> omega
    exact (memS x hSecond).trans (memF x hFirst)
  · intro i hi h4 h28 h50 h51 h52 h1
    exact (ixS i hi h4 h52 h1).trans (ixF i hi h28 h50 h51)
  · intro i hi
    exact (regS i hi).trans (regF i hi)

theorem prepareProgram_in_caller (before after : Program) (stop : Instruction) (cut arena dRel rRel frontier : ℕ) (D R : Polynomial ℂ)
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
    ∃ ticks final, execute (embedProgram before prepareProgram after stop) ticks initial = some final ∧
      (embedProgram before prepareProgram after stop)[final.pc]? = some stop ∧ final.pc = before.length+75 ∧
      final.indices 1305 = N ∧ final.indices 1284 = M ∧ final.indices 1283 = cut ∧
      final.indices 1528 = shift ∧ final.indices 1504 = frontier ∧ final.indices 1601 = frontier+2*(N+M) ∧
      highPart shift D ≠ 0 ∧ 0 < N ∧ M ≤ N ∧
      (highPart shift R).natDegree ≤ (highPart shift D).natDegree ∧
      (highPart shift D).degree < (N : WithBot ℕ) ∧ (highPart shift R).degree < (M : WithBot ℕ) ∧
      (∀ i < N, readComplex final.memory (arena+frontier) i = (highPart shift D).coeff i) ∧
      (∀ i < M, readComplex final.memory (arena+frontier+2*N) i = (highPart shift R).coeff i) ∧
      (∀ x, x < arena+frontier ∨ arena+frontier+2*(N+M) ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → i ≠ 1504 → i ≠ 1528 → i ≠ 1550 → i ≠ 1551 → i ≠ 1552 → i ≠ 1601 →
        final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 11*(N+M)+55 := by
  dsimp only
  have h := prepareProgram_correct cut arena dRel rRel frontier D R hD hRem hLower hBeforeD hBeforeR
    {initial with pc := 0} rfl hCut hDegreeD hCountD hCountR hArena hDRel hRRel hFrontier hDWords hRWords
  dsimp only at h
  obtain ⟨ticks,final,hRun,hHalt,hPc,hRest⟩ := h
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before prepareProgram after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before prepareProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hRest⟩

end NLAPolynomialSecondHighPart
end
